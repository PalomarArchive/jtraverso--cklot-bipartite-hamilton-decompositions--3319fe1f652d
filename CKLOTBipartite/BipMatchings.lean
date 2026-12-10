/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.NonCrit1

/-!
# Matching decompositions for Lemma 4.2.7

* `exists_equitable_matchCol_gen`: equitable matching colourings of an arbitrary (oriented) edge
  set with `Δ + 1` colours (Vizing and the equitable recolouring of the robust-expanders package;
  memoir Corollary 1.4.6), colour classes vertex-disjoint;
* `many_big_classes`: in an equitable decomposition of `m ≥ t(k − 1)` edges into `k ≥ t + r`
  classes, at least `r` classes have at least `t` edges (the counting in the proof of
  Lemma 4.2.7);
* `edgeDeg_pairs_le`; `orientPairs G X` (each edge of `G[X]` once) with
  `card_pairs_eq_two_mul` and `edgeDeg_orientPairs_le`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Equitable matching colouring, general form** (same proof as `exists_equitable_matchCol`):
`E` is a set of oriented edges (no loops, each edge once); if `Δ(E) ≤ d`, then `E` has a colouring
with `d + 1` matchings (vertex-disjoint pairs) whose sizes differ by at most one. -/
theorem exists_equitable_matchCol_gen {E : Finset (V × V)} (hne : ∀ p ∈ E, p.1 ≠ p.2)
    (horient : ∀ p ∈ E, ∀ p' ∈ E, s(p.1, p.2) = s(p'.1, p'.2) → p = p')
    {d : ℕ} (hdeg : ∀ v, edgeDeg E v ≤ d) :
    ∃ c : V × V → ℕ, (∀ p ∈ E, c p < d + 1) ∧
      (∀ p ∈ E, ∀ p' ∈ E, c p = c p' → p ≠ p' →
        p.1 ≠ p'.1 ∧ p.1 ≠ p'.2 ∧ p.2 ≠ p'.1 ∧ p.2 ≠ p'.2) ∧
      ∀ i < d + 1, ∀ j < d + 1, #(cls E c i) ≤ #(cls E c j) + 1 := by
  obtain ⟨C⟩ := SimpleGraph.MultiGraph.ofSimpleGraph_vizing (pairGraph E) d
    (fun v => (degree_pairGraph_le E v).trans (hdeg v))
  obtain ⟨C', hC'⟩ := C.exists_equitable
  have hmult : ∀ e, (SimpleGraph.MultiGraph.ofSimpleGraph (pairGraph E)).mult e =
      if e ∈ (pairGraph E).edgeSet then 1 else 0 := fun e => rfl
  have hcolle : ∀ e i, C'.col e i ≤ ∑ j, C'.col e j := fun e i =>
    single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)
  have hcol1 : ∀ e i, C'.col e i ≤ 1 := by
    intro e i
    have h := C'.sum_col e
    have := hcolle e i
    rw [hmult] at h
    split_ifs at h <;> omega
  have hedge : ∀ e i, C'.col e i = 1 → e ∈ (pairGraph E).edgeSet := by
    intro e i h1
    by_contra hn
    have h := C'.sum_col e
    have := hcolle e i
    rw [hmult] at h
    simp only [hn, ↓reduceIte] at h
    omega
  have huniq : ∀ e i j, C'.col e i = 1 → C'.col e j = 1 → i = j := by
    intro e i j hi hj
    by_contra hij
    have h := C'.sum_col e
    have h2 : C'.col e i + C'.col e j ≤ ∑ k, C'.col e k := by
      rw [← sum_pair hij]; exact sum_le_sum_of_subset (subset_univ _)
    rw [hmult] at h
    split_ifs at h <;> omega
  have hprop : ∀ e e' i x, C'.col e i = 1 → C'.col e' i = 1 → x ∈ e → x ∈ e' → e = e' := by
    intro e e' i x he he' hx hx'
    by_contra hne
    have h := C'.proper x i
    have h2 : C'.col e i + C'.col e' i ≤
        ∑ f ∈ univ.filter (fun f : Sym2 V => x ∈ f), C'.col f i := by
      rw [← sum_pair (f := fun f => C'.col f i) hne]
      exact sum_le_sum_of_subset fun f hf => by
        simp only [mem_insert, mem_singleton] at hf
        rcases hf with rfl | rfl <;> simp [hx, hx']
    omega
  have hex : ∀ p ∈ E, ∃ i, C'.col s(p.1, p.2) i = 1 := by
    intro p hp
    have hmem : s(p.1, p.2) ∈ (pairGraph E).edgeSet :=
      (SimpleGraph.mem_edgeSet _).mpr ⟨hne p hp, Or.inl hp⟩
    have h := C'.sum_col s(p.1, p.2)
    rw [hmult, if_pos hmem] at h
    by_contra hn
    push Not at hn
    have : ∀ i, C'.col s(p.1, p.2) i = 0 := fun i => by
      have := hcol1 s(p.1, p.2) i; have := hn i; omega
    simp [this] at h
  classical
  let c : V × V → ℕ := fun p =>
    if h : ∃ i, C'.col s(p.1, p.2) i = 1 then (Classical.choose h : Fin (d + 1)).val else 0
  have hc : ∀ p ∈ E, ∀ i : Fin (d + 1), C'.col s(p.1, p.2) i = 1 ↔ c p = i.val := by
    intro p hp i
    have h := hex p hp
    have hspec := Classical.choose_spec h
    simp only [c, h, ↓reduceDIte]
    constructor
    · intro hi; rw [huniq _ _ _ hspec hi]
    · intro hi
      rw [← Fin.ext_iff.mpr hi]
      exact hspec
  have hlt : ∀ p ∈ E, c p < d + 1 := by
    intro p hp
    simp only [c, hex p hp, ↓reduceDIte]
    exact (Classical.choose (hex p hp)).isLt
  -- the classes and the colour masses
  have hmass : ∀ i : Fin (d + 1), #(cls E c i) = C'.colourMass i := by
    intro i
    have hm : C'.colourMass i = #(univ.filter fun e : Sym2 V => C'.col e i = 1) := by
      rw [card_filter]
      show ∑ e, C'.col e i = _
      refine sum_congr rfl fun e _ => ?_
      have := hcol1 e i
      split_ifs with h <;> omega
    rw [hm]
    have himg : (cls E c i).image (fun p => s(p.1, p.2)) =
        univ.filter fun e : Sym2 V => C'.col e i = 1 := by
      ext e
      simp only [mem_image, mem_cls, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨p, ⟨hp, hpi⟩, rfl⟩
        exact (hc p hp i).mpr hpi
      · intro he
        have hmem := hedge e i he
        induction e using Sym2.ind with
        | h a b =>
          rw [SimpleGraph.mem_edgeSet] at hmem
          rcases hmem.2 with hab | hba
          · exact ⟨(a, b), ⟨hab, (hc _ hab i).mp he⟩, rfl⟩
          · refine ⟨(b, a), ⟨hba, (hc _ hba i).mp (by rw [Sym2.eq_swap]; exact he)⟩, ?_⟩
            exact Sym2.eq_swap
    rw [← himg, card_image_of_injOn]
    intro p hp p' hp' h
    exact horient p (mem_cls.mp hp).1 p' (mem_cls.mp hp').1 h
  refine ⟨c, hlt, ?_, ?_⟩
  · intro p hp p' hp' hcc hpp
    set i : Fin (d + 1) := ⟨c p, hlt p hp⟩
    have h1 : C'.col s(p.1, p.2) i = 1 := (hc p hp i).mpr rfl
    have h2 : C'.col s(p'.1, p'.2) i = 1 := (hc p' hp' i).mpr hcc.symm
    have hne' : s(p.1, p.2) ≠ s(p'.1, p'.2) := fun h => hpp (horient p hp p' hp' h)
    refine ⟨fun h => hne' ?_, fun h => hne' ?_, fun h => hne' ?_, fun h => hne' ?_⟩
    · exact hprop _ _ i p.1 h1 h2 (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_left _ _)
    · exact hprop _ _ i p.1 h1 h2 (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_right _ _)
    · exact hprop _ _ i p.2 h1 h2 (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_left _ _)
    · exact hprop _ _ i p.2 h1 h2 (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_right _ _)
  · intro i hi j hj
    have := hC' ⟨i, hi⟩ ⟨j, hj⟩
    rw [← hmass, ← hmass] at this
    exact this

/-- **Counting** (proof of Lemma 4.2.7). -/
theorem many_big_classes {k t r m : ℕ} (s : ℕ → ℕ) (heq : ∀ i < k, ∀ j < k, s i ≤ s j + 1)
    (hsum : ∑ i ∈ range k, s i = m) (hm : t * (k - 1) ≤ m) (hk : t + r ≤ k) :
    r ≤ #((range k).filter fun i => t ≤ s i) := by
  by_contra hlt
  push Not at hlt
  set Big := (range k).filter fun i => t ≤ s i with hBig
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have : Big = range k := filter_true_of_mem fun i _ => Nat.zero_le _
    rw [this, card_range] at hlt; omega
  obtain ⟨i0, hi0, hs0⟩ : ∃ i0 < k, s i0 < t := by
    by_contra h
    push Not at h
    have : Big = range k := filter_true_of_mem fun i hi => h i (mem_range.1 hi)
    rw [this, card_range] at hlt; omega
  have hb : ∀ i ∈ range k, s i ≤ (t - 1) + (if t ≤ s i then 1 else 0) := by
    intro i hi
    have := heq i (mem_range.1 hi) i0 hi0
    split_ifs with h <;> omega
  have h1 : m ≤ k * (t - 1) + #Big := by
    rw [← hsum]
    calc ∑ i ∈ range k, s i ≤ ∑ i ∈ range k, ((t - 1) + if t ≤ s i then 1 else 0) :=
          sum_le_sum hb
      _ = k * (t - 1) + #Big := by
          rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, hBig, card_filter]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hm h1
  nlinarith

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mem_pairs {X Y : Finset V} {p : V × V} :
    p ∈ pairs G X Y ↔ p.1 ∈ X ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2 := by
  simp [pairs]

theorem edgeDeg_pairs_le {S T : Finset V} (v : V) :
    edgeDeg (pairs G S T) v ≤ (if v ∈ S then #T else 0) + (if v ∈ T then #S else 0) := by
  unfold edgeDeg
  have hsub : (pairs G S T).filter (fun p => p.1 = v ∨ p.2 = v) ⊆
      ((pairs G S T).filter fun p => p.1 = v) ∪ ((pairs G S T).filter fun p => p.2 = v) := by
    intro p hp; simp only [mem_filter, mem_union] at hp ⊢; tauto
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add ?_ ?_))
  · split_ifs with hv
    · refine card_le_card_of_injOn Prod.snd ?_ ?_
      · intro p hp
        have hp' := mem_coe.1 hp
        rw [mem_filter, mem_pairs] at hp'
        exact mem_coe.2 hp'.1.2.1
      · intro p hp q hq h
        have hp' := mem_coe.1 hp
        have hq' := mem_coe.1 hq
        rw [mem_filter] at hp' hq'
        exact Prod.ext (hp'.2.trans hq'.2.symm) h
    · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      intro p hp h
      rw [mem_pairs] at hp
      exact hv (h ▸ hp.1)
  · split_ifs with hv
    · refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        have hp' := mem_coe.1 hp
        rw [mem_filter, mem_pairs] at hp'
        exact mem_coe.2 hp'.1.1
      · intro p hp q hq h
        have hp' := mem_coe.1 hp
        have hq' := mem_coe.1 hq
        rw [mem_filter] at hp' hq'
        exact Prod.ext h (hp'.2.trans hq'.2.symm)
    · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      intro p hp h
      rw [mem_pairs] at hp
      exact hv (h ▸ hp.2.1)

/-- The edges of `G[X]`, each once (oriented along `Fintype.equivFin`). -/
noncomputable def orientPairs (X : Finset V) : Finset (V × V) :=
  (pairs G X X).filter fun p => (Fintype.equivFin V p.1 : ℕ) < Fintype.equivFin V p.2

variable {G}

theorem mem_orientPairs {X : Finset V} {p : V × V} :
    p ∈ orientPairs G X ↔ (p.1 ∈ X ∧ p.2 ∈ X ∧ G.Adj p.1 p.2) ∧
      (Fintype.equivFin V p.1 : ℕ) < Fintype.equivFin V p.2 := by
  rw [orientPairs, mem_filter, mem_pairs]

theorem orientPairs_ne {X : Finset V} {p : V × V} (hp : p ∈ orientPairs G X) : p.1 ≠ p.2 :=
  (mem_orientPairs.1 hp).1.2.2.ne

theorem swap_not_mem_orientPairs {X : Finset V} {p : V × V} (hp : p ∈ orientPairs G X) :
    p.swap ∉ orientPairs G X := by
  intro h
  have h1 := (mem_orientPairs.1 hp).2
  have h2 := (mem_orientPairs.1 h).2
  simp only [Prod.fst_swap, Prod.snd_swap] at h2
  omega

theorem orientPairs_orient {X : Finset V} {p q : V × V} (hp : p ∈ orientPairs G X)
    (hq : q ∈ orientPairs G X) (h : s(p.1, p.2) = s(q.1, q.2)) : p = q := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exfalso
    have e : q = p.swap := Prod.ext h2.symm h1.symm
    exact swap_not_mem_orientPairs hp (e ▸ hq)

theorem card_pairs_eq_two_mul (X : Finset V) : #(pairs G X X) = 2 * #(orientPairs G X) := by
  have hsplit := card_filter_add_card_filter_not (s := pairs G X X)
    (fun p => (Fintype.equivFin V p.1 : ℕ) < Fintype.equivFin V p.2)
  have himg : (pairs G X X).filter (fun p => ¬ (Fintype.equivFin V p.1 : ℕ) <
      Fintype.equivFin V p.2) = (orientPairs G X).image Prod.swap := by
    ext p
    rw [mem_filter, mem_pairs, mem_image]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨p.swap, mem_orientPairs.2 ⟨⟨h2, h1, h3.symm⟩, ?_⟩, Prod.swap_swap p⟩
      simp only [Prod.fst_swap, Prod.snd_swap]
      have hne : Fintype.equivFin V p.1 ≠ Fintype.equivFin V p.2 :=
        fun h => h3.ne ((Fintype.equivFin V).injective h)
      have : (Fintype.equivFin V p.1 : ℕ) ≠ Fintype.equivFin V p.2 := fun h => hne (Fin.ext h)
      omega
    · rintro ⟨q, hq, rfl⟩
      have := mem_orientPairs.1 hq
      simp only [Prod.fst_swap, Prod.snd_swap]
      exact ⟨⟨this.1.2.1, this.1.1, this.1.2.2.symm⟩, by omega⟩
  rw [himg, card_image_of_injective _ Prod.swap_injective] at hsplit
  rw [← hsplit, orientPairs]
  ring

/-- Every edge of `orientPairs G X` at `v` gives a distinct neighbour of `v` in `X`. -/
theorem edgeDeg_orientPairs_le (X : Finset V) (v : V) :
    edgeDeg (orientPairs G X) v ≤ neighboursIn G X v := by
  unfold edgeDeg neighboursIn
  refine card_le_card_of_injOn (fun p => if p.1 = v then p.2 else p.1) ?_ ?_
  · intro p hp
    have hp' := mem_coe.1 hp
    rw [mem_filter, mem_orientPairs] at hp'
    obtain ⟨⟨⟨h1, h2, h3⟩, -⟩, h4⟩ := hp'
    refine mem_coe.2 (mem_filter.2 ⟨?_, ?_⟩)
    · rw [SimpleGraph.mem_neighborFinset]
      dsimp only
      split_ifs with h
      · exact h ▸ h3
      · have : p.2 = v := h4.resolve_left h
        exact this ▸ h3.symm
    · dsimp only
      split_ifs <;> assumption
  · intro p hp q hq h
    have hp' := mem_coe.1 hp
    have hq' := mem_coe.1 hq
    rw [mem_filter] at hp' hq'
    have op := (mem_orientPairs.1 hp'.1).2
    have oq := (mem_orientPairs.1 hq'.1).2
    simp only at h
    by_cases hp1 : p.1 = v <;> by_cases hq1 : q.1 = v <;> simp only [hp1, hq1, ↓reduceIte] at h
    · exact Prod.ext (hp1.trans hq1.symm) h
    · have hq2 : q.2 = v := hq'.2.resolve_left hq1
      exfalso
      rw [h] at op
      rw [hq2] at oq
      rw [hp1] at op
      omega
    · have hp2 : p.2 = v := hp'.2.resolve_left hp1
      exfalso
      rw [h, hp2] at op
      rw [hq1] at oq
      omega
    · exact Prod.ext h ((hp'.2.resolve_left hp1).trans (hq'.2.resolve_left hq1).symm)

theorem edgeDeg_orientPairs_of_not_mem {X : Finset V} {v : V} (hv : v ∉ X) :
    edgeDeg (orientPairs G X) v = 0 := by
  unfold edgeDeg
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p hp h
  have := (mem_orientPairs.1 hp).1
  rcases h with h | h
  · exact hv (h ▸ this.1)
  · exact hv (h ▸ this.2.1)

end CKLOT
