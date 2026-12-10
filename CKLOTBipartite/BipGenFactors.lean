/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CyclicFactors

/-!
# 1-factors extending general balanced path sequences (CKLOT, Lemma 5.4.3)

P4a's `exists_cyclic_factors` assumes home-local path sequences that are matchings. The balanced
extensions of the bipartite case (Lemma 5.5.3) consist of paths of length two (`A → B → A`) plus
balancing arcs, meeting up to eleven clusters. Here a *general path sequence* is a set of arcs with
distinct tails, distinct heads and no loops which is locally balanced (`IsGenPS`); the number of
path sequences with a tail in `V_t` or a head in `V_{t+1}` is bounded by `P` for every `t`
(the "moreover part" of (BE3)). The proof is that of `exists_cyclic_factors`.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `q` general path sequences, locally balanced with respect to the cycle of clusters. -/
structure IsGenPS {k q : ℕ} (cl : Fin k → Finset X) (PS : Fin q → Finset (X × X)) : Prop where
  tail_inj : ∀ s, ∀ a ∈ PS s, ∀ b ∈ PS s, a.1 = b.1 → a = b
  head_inj : ∀ s, ∀ a ∈ PS s, ∀ b ∈ PS s, a.2 = b.2 → a = b
  loop : ∀ s, ∀ a ∈ PS s, a.1 ≠ a.2
  balanced : ∀ s t, #((PS s).filter (·.1 ∈ cl t)) = #((PS s).filter (·.2 ∈ cl (finRotate k t)))

/-- **1-factors extending general balanced path sequences** (Lemma 5.4.3). -/
theorem exists_gen_factors {k m q δ Δ e₀ P r₀ : ℕ} (cl : Fin k → Finset X)
    (hcard : ∀ t, #(cl t) = m) (hdisj : Pairwise fun a b => Disjoint (cl a) (cl b))
    (hcov : ∀ x, ∃ t, x ∈ cl t) (R : X → X → Prop)
    (hδU : ∀ t, ∀ u ∈ cl t, δ ≤ #((cl (finRotate k t)).filter (R u ·)))
    (hδW : ∀ t, ∀ w ∈ cl (finRotate k t), δ ≤ #((cl t).filter (R · w)))
    (hΔW : ∀ t, ∀ w ∈ cl (finRotate k t), #((cl t).filter (R · w)) ≤ Δ)
    (PS : Fin q → Finset (X × X)) (hPS : IsGenPS cl PS)
    (he₀ : ∀ s t, #((PS s).filter (·.2 ∈ cl t)) ≤ e₀)
    (hP : ∀ t, #(univ.filter fun s => ∃ a ∈ PS s, a.1 ∈ cl t ∨ a.2 ∈ cl (finRotate k t)) ≤ P)
    (hsize : m ≤ 2 * (δ - e₀ - P)) (hqr : q ≤ r₀) (hrδ : r₀ ≤ δ - P)
    (hδΔ : δ - P ≤ Δ) (hrm : r₀ ≤ m)
    (hkey : (m - r₀) * (Δ - r₀) ≤ r₀ * (δ - P - r₀)) :
    ∃ F : Fin q → Equiv.Perm X,
      (∀ s, ∀ a ∈ PS s, F s a.1 = a.2) ∧
      (∀ s x, (∀ a ∈ PS s, a.1 ≠ x) → ∀ t, x ∈ cl t →
        R x (F s x) ∧ F s x ∈ cl (finRotate k t)) ∧
      (∀ s s' x, s ≠ s' → (∀ a ∈ PS s, a.1 ≠ x) → (∀ a ∈ PS s', a.1 ≠ x) → F s x ≠ F s' x) := by
  set nx := finRotate k with hnx
  let Tl : Fin k → Fin q → Finset X := fun t s => ((PS s).filter (·.1 ∈ cl t)).image Prod.fst
  let Hd : Fin k → Fin q → Finset X := fun t s => ((PS s).filter (·.2 ∈ cl (nx t))).image Prod.snd
  let T : Fin k → Finset (Fin q) :=
    fun t => univ.filter fun s => ∃ a ∈ PS s, a.1 ∈ cl t ∨ a.2 ∈ cl (nx t)
  have hmemTl : ∀ t s x, x ∈ Tl t s ↔ ∃ a ∈ PS s, a.1 = x ∧ x ∈ cl t := by
    intro t s x
    simp only [Tl, mem_image, mem_filter]
    constructor
    · rintro ⟨a, ⟨ha, hat⟩, rfl⟩; exact ⟨a, ha, rfl, hat⟩
    · rintro ⟨a, ha, rfl, hat⟩; exact ⟨a, ⟨ha, hat⟩, rfl⟩
  have hmemHd : ∀ t s x, x ∈ Hd t s ↔ ∃ a ∈ PS s, a.2 = x ∧ x ∈ cl (nx t) := by
    intro t s x
    simp only [Hd, mem_image, mem_filter]
    constructor
    · rintro ⟨a, ⟨ha, hat⟩, rfl⟩; exact ⟨a, ha, rfl, hat⟩
    · rintro ⟨a, ha, rfl, hat⟩; exact ⟨a, ⟨ha, hat⟩, rfl⟩
  have hTl : ∀ t s, Tl t s ⊆ cl t := fun t s x hx => by
    obtain ⟨a, -, -, h⟩ := (hmemTl t s x).mp hx
    exact h
  have hHd : ∀ t s, Hd t s ⊆ cl (nx t) := fun t s x hx => by
    obtain ⟨a, -, -, h⟩ := (hmemHd t s x).mp hx
    exact h
  have hcardTl : ∀ t s, #(Tl t s) = #((PS s).filter (·.1 ∈ cl t)) := by
    intro t s
    exact card_image_of_injOn fun a ha b hb hab =>
      hPS.tail_inj s a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
  have hcardHd : ∀ t s, #(Hd t s) = #((PS s).filter (·.2 ∈ cl (nx t))) := by
    intro t s
    exact card_image_of_injOn fun a ha b hb hab =>
      hPS.head_inj s a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
  have hTH : ∀ t s, #(Tl t s) = #(Hd t s) := fun t s => by
    rw [hcardTl, hcardHd]; exact hPS.balanced s t
  have he₀' : ∀ t s, #(Hd t s) ≤ e₀ := fun t s => by rw [hcardHd]; exact he₀ s (nx t)
  have hT : ∀ t, #(T t) ≤ P := fun t => hP t
  have hTout : ∀ t s, s ∉ T t → Tl t s = ∅ ∧ Hd t s = ∅ := by
    intro t s hs
    simp only [T, mem_filter, mem_univ, true_and, not_exists, not_and, not_or] at hs
    constructor
    · rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨a, ha, rfl, hat⟩ := (hmemTl t s x).mp hx
      exact (hs a ha).1 hat
    · rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨a, ha, rfl, hat⟩ := (hmemHd t s x).mp hx
      exact (hs a ha).2 hat
  have hpair : ∀ t, ∃ g : Fin q → X → X, ∀ s,
      (∀ u ∈ cl t \ Tl t s, g s u ∈ cl (nx t) \ Hd t s ∧ R u (g s u)) ∧
      Set.InjOn (g s) ↑(cl t \ Tl t s) ∧
      ∀ s', s ≠ s' → ∀ u ∈ cl t \ Tl t s, u ∈ cl t \ Tl t s' → g s u ≠ g s' u := fun t =>
    exists_pair_matchings R (hcard t) (hcard (nx t)) (hδU t) (hδW t) (hΔW t) (Tl t) (Hd t)
      (hTl t) (hHd t) (hTH t) (he₀' t) (T t) (hTout t) (hT t) hsize hqr hrδ hδΔ hrm hkey
  choose g hg using hpair
  choose clu hclu using hcov
  have hclu_eq : ∀ x t, x ∈ cl t → clu x = t := fun x t hx => eq_of_mem_cl hdisj (hclu x) hx
  have hnotTl : ∀ s x, (∀ a ∈ PS s, a.1 ≠ x) → ∀ t, x ∉ Tl t s := fun s x hx t h => by
    obtain ⟨a, ha, h1, -⟩ := (hmemTl t s x).mp h
    exact hx a ha h1
  let f : Fin q → X → X := fun s x =>
    if h : ∃ a ∈ PS s, a.1 = x then h.choose.2 else g (clu x) s x
  have hf_tail : ∀ s, ∀ a ∈ PS s, f s a.1 = a.2 := by
    intro s a ha
    have h : ∃ b ∈ PS s, b.1 = a.1 := ⟨a, ha, rfl⟩
    simp only [f, h, ↓reduceDIte]
    obtain ⟨hb, hb1⟩ := h.choose_spec
    rw [hPS.tail_inj s _ hb a ha hb1]
  have hf_non : ∀ s x, (∀ a ∈ PS s, a.1 ≠ x) → f s x = g (clu x) s x := by
    intro s x hx
    have h : ¬ ∃ a ∈ PS s, a.1 = x := fun ⟨a, ha, h1⟩ => hx a ha h1
    simp only [f, h, ↓reduceDIte]
  have hf_non_mem : ∀ s x, (∀ a ∈ PS s, a.1 ≠ x) →
      f s x ∈ cl (nx (clu x)) \ Hd (clu x) s ∧ R x (f s x) := by
    intro s x hx
    rw [hf_non s x hx]
    exact (hg (clu x) s).1 x (mem_sdiff.mpr ⟨hclu x, hnotTl s x hx (clu x)⟩)
  have hinj : ∀ s, Function.Injective (f s) := by
    intro s x y hxy
    by_cases hx : ∃ a ∈ PS s, a.1 = x <;> by_cases hy : ∃ a ∈ PS s, a.1 = y
    · obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      rw [hf_tail s a ha, hf_tail s b hb] at hxy
      rw [hPS.head_inj s a ha b hb hxy]
    · exfalso
      push Not at hy
      obtain ⟨a, ha, rfl⟩ := hx
      rw [hf_tail s a ha] at hxy
      have h := hf_non_mem s y hy
      rw [← hxy] at h
      obtain ⟨h1, -⟩ := h
      rw [mem_sdiff] at h1
      exact h1.2 ((hmemHd _ s _).mpr ⟨a, ha, rfl, h1.1⟩)
    · exfalso
      push Not at hx
      obtain ⟨b, hb, rfl⟩ := hy
      rw [hf_tail s b hb] at hxy
      have h := hf_non_mem s x hx
      rw [hxy] at h
      obtain ⟨h1, -⟩ := h
      rw [mem_sdiff] at h1
      exact h1.2 ((hmemHd _ s _).mpr ⟨b, hb, rfl, h1.1⟩)
    · push Not at hx hy
      have h1 := (hf_non_mem s x hx).1
      have h2 := (hf_non_mem s y hy).1
      rw [hxy] at h1
      have hc : clu x = clu y := nx.injective
        (eq_of_mem_cl hdisj (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1)
      rw [hf_non s x hx, hf_non s y hy, hc] at hxy
      exact (hg (clu y) s).2.1 (mem_sdiff.mpr ⟨hc ▸ hclu x, hnotTl s x hx _⟩)
        (mem_sdiff.mpr ⟨hclu y, hnotTl s y hy _⟩) hxy
  refine ⟨fun s => Equiv.ofBijective (f s) (Finite.injective_iff_bijective.mp (hinj s)),
    fun s a ha => hf_tail s a ha, fun s x hx t hxt => ?_, fun s s' x hss' hx hx' => ?_⟩
  · have h := hf_non_mem s x hx
    rw [hclu_eq x t hxt] at h
    exact ⟨h.2, (mem_sdiff.mp h.1).1⟩
  · show f s x ≠ f s' x
    rw [hf_non s x hx, hf_non s' x hx']
    exact (hg (clu x) s).2.2 s' hss' x (mem_sdiff.mpr ⟨hclu x, hnotTl s x hx _⟩)
      (mem_sdiff.mpr ⟨hclu x, hnotTl s' x hx' _⟩)

end CKLOT
