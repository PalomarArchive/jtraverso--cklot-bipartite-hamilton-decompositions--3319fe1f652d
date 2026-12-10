/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipCor437

/-!
# Balanced exceptional systems and their greedy construction (Lemma 4.3.8, generic part)

* `IsBES`: (BES1)–(BES4) for an `(i₁, i₂, i₃, i₄)`-balanced exceptional system, as an explicit
  path system; (BES3) in the equivalent graph form `IsBalanced (psGraph J) 2` (Prop 4.2.5,
  `isBalanced_psGraph_iff`), (BES4) as `e(J) ≤ ε₀n` with `e(J) = |orientPairs (psGraph J)|`.
* `isBalanced_psGraph_of_inside2`: Prop 4.2.5 from the edges inside `A'` and inside `B'`.
* `GoodB`, `exists_bes_step`, `exists_bes_family`: the pendant extension of `M_i` with pendant
  edges from `x ∈ A₀` into `SB i` and from `y ∈ B₀` into `SA i` that avoid all earlier systems
  (generalising `exists_good_step`/`exists_good_family` of Lemma 4.2.7 to per-step target sets and
  to a blocked-neighbour bound that may depend on the earlier systems).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- (BES1)–(BES4). -/
structure IsBES (A A₀ B B₀ : Finset V) {K : ℕ} (Acl Bcl : Fin K → Finset V)
    (i₁ i₂ i₃ i₄ : Fin K) (ε₀ : ℝ) (J : Finset (List V)) : Prop where
  sub : ∀ p ∈ J, ∀ v ∈ p, v ∈ A₀ ∪ B₀ ∪ Acl i₁ ∪ Acl i₂ ∪ Bcl i₃ ∪ Bcl i₄
  inner : ∀ p ∈ J, ∀ v ∈ p.tail.dropLast, v ∈ A₀ ∪ B₀
  cover : ∀ v ∈ A₀ ∪ B₀, ∃ p ∈ J, v ∈ p.tail.dropLast
  edgesAB : ∀ u v, psAdj J u v → u ∈ A ∪ B → v ∈ A ∪ B →
    (u ∈ Acl i₁ ∧ v ∈ Acl i₂) ∨ (u ∈ Acl i₂ ∧ v ∈ Acl i₁) ∨
      (u ∈ Bcl i₃ ∧ v ∈ Bcl i₄) ∨ (u ∈ Bcl i₄ ∧ v ∈ Bcl i₃)
  bal : IsBalanced (psGraph J) 2 A A₀ B B₀
  small : (#(orientPairs (psGraph J) univ) : ℝ) ≤ ε₀ * Fintype.card V

/-- **Proposition 4.2.5** from the edges inside `A'` (`MA`) and inside `B'` (`MB`). -/
theorem isBalanced_psGraph_of_inside2 {R : V → V → Prop} {A A₀ B B₀ : Finset V}
    {P : Finset (List V)} (hpart : IsPart4 A A₀ B B₀) (hP : IsPathSys R P)
    (hQ : IsA0B0Sys A A₀ B B₀ P) (hAB : #A = #B) (MA MB : Finset (V × V))
    (hMA : ∀ e ∈ MA, e.1 ∈ A ∪ A₀ ∧ e.2 ∈ A ∪ A₀ ∧ psAdj P e.1 e.2)
    (hMAs : ∀ e ∈ MA, e.swap ∉ MA)
    (hinA : ∀ u v, u ∈ A ∪ A₀ → v ∈ A ∪ A₀ → psAdj P u v → (u, v) ∈ MA ∨ (v, u) ∈ MA)
    (hMB : ∀ e ∈ MB, e.1 ∈ B ∪ B₀ ∧ e.2 ∈ B ∪ B₀ ∧ psAdj P e.1 e.2)
    (hMBs : ∀ e ∈ MB, e.swap ∉ MB)
    (hinB : ∀ u v, u ∈ B ∪ B₀ → v ∈ B ∪ B₀ → psAdj P u v → (u, v) ∈ MB ∨ (v, u) ∈ MB)
    (hcard : #MA + #B₀ = #MB + #A₀) :
    IsBalanced (psGraph P) 2 A A₀ B B₀ := by
  refine ⟨?_, degree_psGraph_V0 hpart hP hQ⟩
  have key : ∀ (X : Finset V) (M : Finset (V × V)),
      (∀ e ∈ M, e.1 ∈ X ∧ e.2 ∈ X ∧ psAdj P e.1 e.2) → (∀ e ∈ M, e.swap ∉ M) →
      (∀ u v, u ∈ X → v ∈ X → psAdj P u v → (u, v) ∈ M ∨ (v, u) ∈ M) →
      #(pairs (psGraph P) X X) = 2 * #M := by
    intro X M hM hMs hin
    have h1 : pairs (psGraph P) X X = M ∪ M.image Prod.swap := by
      ext p
      rw [mem_pairs, mem_union (s := M), mem_image]
      constructor
      · rintro ⟨h1, h2, h3⟩
        rw [psGraph_adj_of_nodup hP] at h3
        rcases hin _ _ h1 h2 h3 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨_, h, rfl⟩
      · rintro (h | ⟨q, hq, rfl⟩)
        · have := hM p h
          exact ⟨this.1, this.2.1, (psGraph_adj_of_nodup hP).2 this.2.2⟩
        · have := hM q hq
          exact ⟨this.2.1, this.1, (psGraph_adj_of_nodup hP).2 this.2.2.symm⟩
    have hdisj : Disjoint M (M.image Prod.swap) := by
      rw [disjoint_left]
      intro e he he'
      obtain ⟨q, hq, rfl⟩ := mem_image.1 he'
      exact hMs q hq (by simpa using he)
    rw [h1, card_union_of_disjoint hdisj, card_image_of_injective _ Prod.swap_injective]
    ring
  rw [key _ MA hMA hMAs hinA, key _ MB hMB hMBs hinB, card_union_of_disjoint hpart.1,
    card_union_of_disjoint hpart.2.1]
  push_cast
  have : (#MA : ℤ) + #B₀ = #MB + #A₀ := by exact_mod_cast hcard
  have : (#A : ℤ) = #B := by exact_mod_cast hAB
  linarith

section Greedy

variable {G : SimpleGraph V} [DecidableRel G.Adj] {A A₀ B B₀ : Finset V}

/-- A pendant edge `x w` of the `i`-th system: into `SB` from `A₀`, into `SA` from `B₀`, a `G`-edge,
avoiding the earlier systems. -/
def PendB (G : SimpleGraph V) (A₀ B₀ SA SB : Finset V) (Q : ℕ → Finset (List V)) (i : ℕ)
    (x w : V) : Prop :=
  ((x ∈ A₀ ∧ w ∈ SB) ∨ (x ∈ B₀ ∧ w ∈ SA)) ∧ G.Adj x w ∧ ∀ j < i, ¬ psAdj (Q j) x w

/-- The invariant of the greedy construction. -/
def GoodB (G : SimpleGraph V) (A A₀ B B₀ SA SB : Finset V) (M : Finset (List V))
    (Q : ℕ → Finset (List V)) (i : ℕ) (P : Finset (List V)) : Prop :=
  IsPathSys G.Adj P ∧ IsA0B0Sys A A₀ B B₀ P ∧ (∀ p ∈ M, ∃ p' ∈ P, p <:+: p') ∧
  (∀ p' ∈ P, ∀ v ∈ p', (∃ p ∈ M, v ∈ p) ∨ v ∈ A₀ ∪ B₀ ∨ v ∈ SA ∨ v ∈ SB) ∧
  (∀ p' ∈ P, ∀ u v, [u, v] <:+: p' → psAdj M u v ∨ PendB G A₀ B₀ SA SB Q i u v ∨
    PendB G A₀ B₀ SA SB Q i v u)

theorem GoodB.congr {SA SB : Finset V} {M P : Finset (List V)} {Q Q' : ℕ → Finset (List V)}
    {i : ℕ} (h : GoodB G A A₀ B B₀ SA SB M Q i P) (hQ : ∀ j < i, Q' j = Q j) :
    GoodB G A A₀ B B₀ SA SB M Q' i P := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun p' hp' u v huv => ?_⟩
  rcases h5 p' hp' u v huv with h | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨a, b, fun j hj => by rw [hQ j hj]; exact c j hj⟩)
  · exact Or.inr (Or.inr ⟨a, b, fun j hj => by rw [hQ j hj]; exact c j hj⟩)

/-- The neighbours of `x` in `S` blocked by the systems `Q j`, `j < i`. -/
noncomputable def blockedB (Q : ℕ → Finset (List V)) (i : ℕ) (S : Finset V) (x : V) : Finset V :=
  by classical exact S.filter fun w => ∃ j < i, psAdj (Q j) x w

/-- **One greedy step.** -/
theorem exists_bes_step (hpart : IsPart4 A A₀ B B₀) {M : Finset (List V)}
    (hM : IsPathSys G.Adj M) (hMin : ∀ p ∈ M, ∀ v ∈ p.tail.dropLast, v ∈ A₀ ∪ B₀)
    {SA SB : Finset V} (hSA : SA ⊆ A) (hSB : SB ⊆ B)
    (Q : ℕ → Finset (List V)) (i : ℕ) (U : Finset V)
    (hU : ∀ p ∈ M, ∀ w ∈ p, w ∈ A ∪ B → w ∈ U)
    (hsA : ∀ x ∈ A₀, 2 * #(A₀ ∪ B₀) + #(blockedB Q i SB x) + #U ≤ neighboursIn G SB x)
    (hsB : ∀ y ∈ B₀, 2 * #(A₀ ∪ B₀) + #(blockedB Q i SA y) + #U ≤ neighboursIn G SA y) :
    ∃ P, GoodB G A A₀ B B₀ SA SB M Q i P := by
  classical
  let side : V → Finset V := fun x => if x ∈ A₀ then SB else SA
  let Cand : V → Finset V := fun x => (side x).filter fun w =>
    G.Adj x w ∧ (∀ j < i, ¬ psAdj (Q j) x w) ∧ w ∉ U
  have hsize : ∀ x ∈ A₀ ∪ B₀, 2 * #(A₀ ∪ B₀) ≤ #(Cand x) := by
    intro x hx
    have hsub : (side x).filter (G.Adj x) ⊆ Cand x ∪ blockedB Q i (side x) x ∪ U := by
      intro w hw
      rw [mem_filter] at hw
      by_cases h1 : ∀ j < i, ¬ psAdj (Q j) x w
      · by_cases h2 : w ∈ U
        · exact mem_union_right _ h2
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hw.1, hw.2, h1, h2⟩))
      · push Not at h1
        refine mem_union_left _ (mem_union_right _ ?_)
        unfold blockedB
        exact mem_filter.2 ⟨hw.1, h1⟩
    have h1 := card_le_card hsub
    have h2 := card_union_le (Cand x ∪ blockedB Q i (side x) x) U
    have h3 := card_union_le (Cand x) (blockedB Q i (side x) x)
    have h4 : 2 * #(A₀ ∪ B₀) + #(blockedB Q i (side x) x) + #U ≤
        #((side x).filter (G.Adj x)) := by
      rw [← neighboursIn_eq_card_filter_adj (G := G)]
      by_cases hxA : x ∈ A₀
      · simp only [side, hxA, ↓reduceIte]; exact hsA x hxA
      · have hxB : x ∈ B₀ := (mem_union.1 hx).resolve_left hxA
        simp only [side, hxA, ↓reduceIte]; exact hsB x hxB
    omega
  have hsideAB : ∀ x w, w ∈ side x → w ∈ A ∪ B := by
    intro x w hw
    by_cases hxA : x ∈ A₀
    · simp only [side, hxA, ↓reduceIte] at hw; exact mem_union_right _ (hSB hw)
    · simp only [side, hxA, ↓reduceIte] at hw; exact mem_union_left _ (hSA hw)
  obtain ⟨P', hP', hQ', hinf, hverts, hedge, -⟩ := exists_pendant_extension (R := G.Adj)
    (fun u v h => h.symm) hpart hM hMin Cand
    (fun x hx w hw => by
      have hw' := (mem_filter.1 hw).1
      simp only [side, hx, ↓reduceIte] at hw'; exact hSB hw')
    (fun y hy w hw => by
      have : y ∉ A₀ := fun h =>
        not_mem_AA0_of_B' hpart (mem_union_right _ hy) (mem_union_right _ h)
      have hw' := (mem_filter.1 hw).1
      simp only [side, this, ↓reduceIte] at hw'; exact hSA hw')
    (fun x _ w hw => (mem_filter.1 hw).2.1)
    (fun x _ w hw p hp hwp => by
      have hw' := mem_filter.1 hw
      exact hw'.2.2.2 (hU p hp w hwp (hsideAB x w hw'.1)))
    hsize
  have hpend : ∀ x w, x ∈ A₀ ∪ B₀ → w ∈ Cand x → PendB G A₀ B₀ SA SB Q i x w := by
    intro x w hx hw
    have hw' := mem_filter.1 hw
    refine ⟨?_, hw'.2.1, hw'.2.2.1⟩
    have hw1 := hw'.1
    by_cases hxA : x ∈ A₀
    · simp only [side, hxA, ↓reduceIte] at hw1; exact Or.inl ⟨hxA, hw1⟩
    · simp only [side, hxA, ↓reduceIte] at hw1
      exact Or.inr ⟨(mem_union.1 hx).resolve_left hxA, hw1⟩
  refine ⟨P', hP', hQ', hinf, fun p' hp' v hv => ?_, fun p' hp' u v huv => ?_⟩
  · rcases hverts p' hp' v hv with h | h | ⟨x, hx, hvx⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hv' := (mem_filter.1 hvx).1
      by_cases hxA : x ∈ A₀
      · simp only [side, hxA, ↓reduceIte] at hv'; exact Or.inr (Or.inr (Or.inr hv'))
      · simp only [side, hxA, ↓reduceIte] at hv'; exact Or.inr (Or.inr (Or.inl hv'))
  · rcases hedge p' hp' u v huv with h | ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (hpend u v hu hv))
    · exact Or.inr (Or.inr (hpend v u hv hu))

/-- **The greedy construction** of `Q₀, …, Q_{R−1}`; the size hypotheses may use the invariant
of the systems already built. -/
theorem exists_bes_family (hpart : IsPart4 A A₀ B B₀) (Mi : ℕ → Finset (List V)) (R : ℕ)
    (SA SB : ℕ → Finset V) (hSA : ∀ i, SA i ⊆ A) (hSB : ∀ i, SB i ⊆ B)
    (hMi : ∀ i < R, IsPathSys G.Adj (Mi i) ∧ ∀ p ∈ Mi i, ∀ v ∈ p.tail.dropLast, v ∈ A₀ ∪ B₀)
    (U : ℕ → Finset V) (hU : ∀ i < R, ∀ p ∈ Mi i, ∀ w ∈ p, w ∈ A ∪ B → w ∈ U i)
    (hs : ∀ i < R, ∀ Q : ℕ → Finset (List V),
      (∀ j < i, GoodB G A A₀ B B₀ (SA j) (SB j) (Mi j) Q j (Q j)) →
      (∀ x ∈ A₀, 2 * #(A₀ ∪ B₀) + #(blockedB Q i (SB i) x) + #(U i) ≤
        neighboursIn G (SB i) x) ∧
      (∀ y ∈ B₀, 2 * #(A₀ ∪ B₀) + #(blockedB Q i (SA i) y) + #(U i) ≤
        neighboursIn G (SA i) y)) :
    ∃ Q : ℕ → Finset (List V), ∀ i < R, GoodB G A A₀ B B₀ (SA i) (SB i) (Mi i) Q i (Q i) := by
  suffices h : ∀ r ≤ R, ∃ Q : ℕ → Finset (List V), ∀ i < r,
      GoodB G A A₀ B B₀ (SA i) (SB i) (Mi i) Q i (Q i) from h R le_rfl
  intro r
  induction r with
  | zero => intro _; exact ⟨fun _ => ∅, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ r ih =>
    intro hr
    obtain ⟨Q, hQ⟩ := ih (by omega)
    obtain ⟨hsA, hsB⟩ := hs r (by omega) Q hQ
    obtain ⟨P, hP⟩ := exists_bes_step hpart (hMi r (by omega)).1 (hMi r (by omega)).2
      (hSA r) (hSB r) Q r (U r) (hU r (by omega)) hsA hsB
    refine ⟨fun j => if j = r then P else Q j, fun i hi => ?_⟩
    have hQ' : ∀ j < i, (fun j => if j = r then P else Q j) j = Q j := fun j hj => by
      simp only; rw [if_neg (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have e : (fun j => if j = r then P else Q j) i = Q i := by
        simp only; rw [if_neg (by omega)]
      rw [e]
      exact (hQ i hi).congr hQ'
    · have e : (fun j => if j = i then P else Q j) i = P := by simp
      rw [e]
      exact hP.congr hQ'

end Greedy

end CKLOT
