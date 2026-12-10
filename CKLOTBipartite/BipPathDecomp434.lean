/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipSparseRemoval
public import CKLOTBipartite.BipLemma427

/-!
# Lemma 4.3.4: path systems with interior vertices in `A₀` from an equitable colouring

`H` is a graph with `Δ(H) ≤ 2k − 2`, `d_H(x) ≤ k − 1` for `x ∉ A₀` and `Δ(H[A₀]) ≤ k − 1`
(the memoir's `D = 2k`). As in the memoir, every `a ∈ A₀` is split into two copies: copy `0`
carries the `A₀`-edges of `a` and a set `S a` of `min(k − 1 − d(a, A₀), d(a, A₀ᶜ))` further edges,
copy `1` the remaining edges (the memoir's maximal subgraph `G₁` is replaced by this explicit
choice). The split graph (vertex set `V × Bool`) has maximum degree `≤ k − 1`, so it has an
equitable colouring with `k` matchings (`exists_equitable_matchCol_gen`). The class `s` gives the
oriented edge set `Q s`; its copy-`1` edges `M₁` (oriented from `A₀`) and the other edges `M₂` are
matchings in `V` with `M₁`-targets not covered by `M₂`, so `compSys M₁ M₂` (`BipComponents`) is an
explicit path system whose interior vertices lie in `A₀`.

`lemma_4_3_4`: the `k` path systems `P s` have edge sets `Q s` (`psAdj (P s) u v ↔ uv ∈ Q s`),
the `Q s` partition the (oriented) edges of `H`, and `|Q s| ≤ |Q s'| + 1`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The copy of `u` used by the edge `uv`: copy `1` iff `u ∈ A₀`, `v ∉ A₀`, `v ∉ S u`. -/
def cbit (A₀ : Finset V) (S : V → Finset V) (u v : V) : Bool :=
  decide (u ∈ A₀ ∧ v ∉ A₀ ∧ v ∉ S u)

/-- The edge `uv` of the split graph. -/
def splitE (A₀ : Finset V) (S : V → Finset V) (p : V × V) : (V × Bool) × (V × Bool) :=
  ((p.1, cbit A₀ S p.1 p.2), (p.2, cbit A₀ S p.2 p.1))

theorem cbit_false {A₀ : Finset V} {S : V → Finset V} {u v : V} (hu : u ∉ A₀) :
    cbit A₀ S u v = false := by
  simp [cbit, hu]

theorem cbit_true {A₀ : Finset V} {S : V → Finset V} {u v : V} (h : cbit A₀ S u v = true) :
    u ∈ A₀ ∧ v ∉ A₀ ∧ v ∉ S u := by
  simpa [cbit] using h

theorem splitE_injective (A₀ : Finset V) (S : V → Finset V) :
    Function.Injective (splitE A₀ S) := by
  intro p p' h
  simp only [splitE, Prod.mk.injEq] at h
  exact Prod.ext h.1.1 h.2.1

/-- **Lemma 4.3.4.** -/
theorem lemma_4_3_4 (H : SimpleGraph V) [DecidableRel H.Adj] (A₀ : Finset V) {k : ℕ}
    (hk : 0 < k) (hΔ : ∀ v, H.degree v ≤ 2 * k - 2) (hA : ∀ v, v ∉ A₀ → H.degree v ≤ k - 1)
    (hA₀ : ∀ v ∈ A₀, neighboursIn H A₀ v ≤ k - 1) :
    ∃ (Q : Fin k → Finset (V × V)) (P : Fin k → Finset (List V)),
      (∀ s, Q s ⊆ orientPairs H univ) ∧
      (∀ p ∈ orientPairs H univ, ∃! s, p ∈ Q s) ∧
      (∀ s s', #(Q s) ≤ #(Q s') + 1) ∧
      (∀ s, IsPathSys H.Adj (P s)) ∧
      (∀ s, ∀ L ∈ P s, ∀ v ∈ L.tail.dropLast, v ∈ A₀) ∧
      (∀ s u v, psAdj (P s) u v ↔ (u, v) ∈ Q s ∨ (v, u) ∈ Q s) := by
  classical
  -- Step A: the sets `S a`
  have hS : ∀ v, ∃ T ⊆ (H.neighborFinset v).filter (· ∉ A₀),
      #T = min (k - 1 - neighboursIn H A₀ v) #((H.neighborFinset v).filter (· ∉ A₀)) :=
    fun v => exists_subset_card_eq (min_le_right _ _)
  choose S hSsub hScard using hS
  have hdegsplit : ∀ v, H.degree v = neighboursIn H A₀ v + #((H.neighborFinset v).filter (· ∉ A₀)) := by
    intro v
    unfold neighboursIn
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (card_filter_add_card_filter_not (s := H.neighborFinset v) (fun w => w ∈ A₀)).symm
  set E := orientPairs H univ with hE
  set φ := splitE A₀ S with hφ
  have hφ1 : ∀ p, (φ p).1 = (p.1, cbit A₀ S p.1 p.2) := fun p => rfl
  have hφ2 : ∀ p, (φ p).2 = (p.2, cbit A₀ S p.2 p.1) := fun p => rfl
  have hφinj : Function.Injective φ := splitE_injective A₀ S
  have hEadj : ∀ p ∈ E, H.Adj p.1 p.2 := fun p hp => (mem_orientPairs.1 hp).1.2.2
  set E' := E.image φ with hE'
  -- Step B: the hypotheses of the equitable colouring
  have hne' : ∀ q ∈ E', q.1 ≠ q.2 := by
    intro q hq h
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    exact orientPairs_ne hp (congrArg Prod.fst h)
  have horient' : ∀ q ∈ E', ∀ q' ∈ E', s(q.1, q.2) = s(q'.1, q'.2) → q = q' := by
    intro q hq q' hq' h
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    obtain ⟨p', hp', rfl⟩ := mem_image.1 hq'
    have h2 := congrArg (Sym2.map Prod.fst) h
    simp only [Sym2.map_mk, hφ1, hφ2] at h2
    rw [orientPairs_orient hp hp' h2]
  have hdeg' : ∀ x : V × Bool, edgeDeg E' x ≤ k - 1 := by
    rintro ⟨w, b⟩
    set T := (H.neighborFinset w).filter fun y => cbit A₀ S w y = b with hT
    have h1 : edgeDeg E' (w, b) ≤ #T := by
      unfold edgeDeg
      refine card_le_card_of_injOn (fun q => if q.1.1 = w then q.2.1 else q.1.1)
        (fun q hq => ?_) (fun q hq q' hq' h => ?_)
      · have hq1 := mem_coe.1 hq
        rw [mem_filter] at hq1
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hq1.1
        have hpw := hq1.2
        have hpne := orientPairs_ne hp
        have hadj := hEadj p hp
        rw [hφ1, hφ2] at hpw
        apply mem_coe.2
        rw [hT, mem_filter, SimpleGraph.mem_neighborFinset]
        rcases hpw with h | h
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, hb⟩ := h
          simp only [hφ1, hφ2, if_pos rfl]
          exact ⟨hadj, hb⟩
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, hb⟩ := h
          simp only [hφ1, hφ2, if_neg hpne]
          exact ⟨hadj.symm, hb⟩
      · have hq1 := mem_coe.1 hq
        have hq2 := mem_coe.1 hq'
        rw [mem_filter] at hq1 hq2
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hq1.1
        obtain ⟨p', hp', rfl⟩ := mem_image.1 hq2.1
        have hpne := orientPairs_ne hp
        have hpne' := orientPairs_ne hp'
        have key : ∀ r : V × V, r.1 ≠ r.2 → ((φ r).1 = (w, b) ∨ (φ r).2 = (w, b)) →
            s(r.1, r.2) = s(w, if (φ r).1.1 = w then (φ r).2.1 else (φ r).1.1) := by
          intro r hr hrw
          rw [hφ1, hφ2] at hrw ⊢
          rcases hrw with h | h
          · simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            simp
          · simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            simp only [if_neg hr]
            exact Sym2.eq_swap
        have e1 := key p hpne hq1.2
        have e2 := key p' hpne' hq2.2
        simp only at h
        rw [h] at e1
        rw [orientPairs_orient hp hp' (e1.trans e2.symm)]
    have h2 : #T ≤ k - 1 := by
      have hsplit := hdegsplit w
      have hScw := hScard w
      by_cases hw : w ∈ A₀
      · have hn := hA₀ w hw
        cases b with
        | false =>
          have hsub : T ⊆ (H.neighborFinset w).filter (· ∈ A₀) ∪ S w := by
            intro y hy
            rw [hT, mem_filter] at hy
            rw [mem_union, mem_filter]
            by_cases hyA : y ∈ A₀
            · exact Or.inl ⟨hy.1, hyA⟩
            · right
              by_contra hyS
              have : cbit A₀ S w y = true := by simp [cbit, hw, hyA, hyS]
              rw [hy.2] at this
              exact Bool.false_ne_true this
          have := (card_le_card hsub).trans (card_union_le _ _)
          have e : #((H.neighborFinset w).filter (· ∈ A₀)) = neighboursIn H A₀ w := rfl
          omega
        | true =>
          have hsub : T ⊆ ((H.neighborFinset w).filter (· ∉ A₀)) \ S w := by
            intro y hy
            rw [hT, mem_filter] at hy
            obtain ⟨-, hyA, hyS⟩ := cbit_true hy.2
            rw [mem_sdiff, mem_filter]
            exact ⟨⟨hy.1, hyA⟩, hyS⟩
          have hc := card_sdiff_add_card_eq_card (hSsub w)
          have := card_le_card hsub
          have hΔw := hΔ w
          omega
      · have hAw := hA w hw
        cases b with
        | false =>
          have : #T ≤ H.degree w := by
            rw [hT, ← SimpleGraph.card_neighborFinset_eq_degree]
            exact card_le_card (filter_subset _ _)
          omega
        | true =>
          have : T = ∅ := by
            rw [hT, filter_eq_empty_iff]
            intro y _
            rw [cbit_false hw]
            exact Bool.false_ne_true
          rw [this, card_empty]
          omega
    exact h1.trans h2
  -- Step C: the colouring
  obtain ⟨c, hc, hdisj, heq⟩ := exists_equitable_matchCol_gen hne' horient' hdeg'
  have hk1 : k - 1 + 1 = k := by omega
  set Q : Fin k → Finset (V × V) := fun s => E.filter fun p => c (φ p) = s.val with hQ
  have hQE : ∀ s, Q s ⊆ E := fun s => filter_subset _ _
  have hQmem : ∀ {s p}, p ∈ Q s ↔ p ∈ E ∧ c (φ p) = s.val := by
    intro s p; rw [hQ, mem_filter]
  -- disjointness of the classes, in `V`-terms
  set we1 : V × V → V × Bool := fun e => (e.1, cbit A₀ S e.1 e.2) with hwe1
  set we2 : V × V → V × Bool := fun e => (e.2, cbit A₀ S e.2 e.1) with hwe2
  have hcls : ∀ s e e', (e ∈ Q s ∨ e.swap ∈ Q s) → (e' ∈ Q s ∨ e'.swap ∈ Q s) →
      s(e.1, e.2) ≠ s(e'.1, e'.2) →
      we1 e ≠ we1 e' ∧ we1 e ≠ we2 e' ∧ we2 e ≠ we1 e' ∧ we2 e ≠ we2 e' := by
    intro s e e' he he' hne
    have main : ∀ p p', p ∈ Q s → p' ∈ Q s → p ≠ p' →
        (φ p).1 ≠ (φ p').1 ∧ (φ p).1 ≠ (φ p').2 ∧ (φ p).2 ≠ (φ p').1 ∧ (φ p).2 ≠ (φ p').2 := by
      intro p p' hp hp' hpp
      rw [hQmem] at hp hp'
      exact hdisj (φ p) (mem_image_of_mem φ hp.1) (φ p') (mem_image_of_mem φ hp'.1)
        (hp.2.trans hp'.2.symm) (fun h => hpp (hφinj h))
    have hsw1 : ∀ e : V × V, we1 e.swap = we2 e := fun e => rfl
    have hsw2 : ∀ e : V × V, we2 e.swap = we1 e := fun e => rfl
    have hp1 : ∀ p : V × V, (φ p).1 = we1 p := fun p => rfl
    have hp2 : ∀ p : V × V, (φ p).2 = we2 p := fun p => rfl
    rcases he with he | he <;> rcases he' with he' | he'
    · have := main e e' he he' (by rintro rfl; exact hne rfl)
      rw [hp1, hp1, hp2, hp2] at this
      exact this
    · have := main e e'.swap he he' (by
        intro h; apply hne; rw [h]; exact Sym2.eq_swap)
      rw [hp1, hp1, hp2, hp2, hsw1, hsw2] at this
      exact ⟨this.2.1, this.1, this.2.2.2, this.2.2.1⟩
    · have := main e.swap e' he he' (by
        intro h; apply hne; rw [← h]; exact Sym2.eq_swap)
      rw [hp1, hp1, hp2, hp2, hsw1, hsw2] at this
      exact ⟨this.2.2.1, this.2.2.2, this.1, this.2.1⟩
    · have := main e.swap e'.swap he he' (by
        intro h; apply hne
        have h' := congrArg Prod.swap h
        simp only [Prod.swap_swap] at h'
        rw [h'])
      rw [hp1, hp1, hp2, hp2, hsw1, hsw1, hsw2, hsw2] at this
      exact ⟨this.2.2.2, this.2.2.1, this.2.1, this.1⟩
  -- the matchings of one class
  set M₁ : Fin k → Finset (V × V) := fun s =>
    ((Q s) ∪ (Q s).image Prod.swap).filter fun e => cbit A₀ S e.1 e.2 = true with hM₁
  set M₂ : Fin k → Finset (V × V) := fun s =>
    (Q s).filter fun e => cbit A₀ S e.1 e.2 = false ∧ cbit A₀ S e.2 e.1 = false with hM₂
  have hM₁mem : ∀ {s e}, e ∈ M₁ s ↔ (e ∈ Q s ∨ e.swap ∈ Q s) ∧ cbit A₀ S e.1 e.2 = true := by
    intro s e
    rw [hM₁, mem_filter, mem_union, mem_image]
    constructor
    · rintro ⟨h | ⟨p, hp, rfl⟩, hb⟩
      · exact ⟨Or.inl h, hb⟩
      · exact ⟨Or.inr (by rwa [Prod.swap_swap]), hb⟩
    · rintro ⟨h | h, hb⟩
      · exact ⟨Or.inl h, hb⟩
      · exact ⟨Or.inr ⟨e.swap, h, Prod.swap_swap e⟩, hb⟩
  have hM₂mem : ∀ {s e}, e ∈ M₂ s ↔ e ∈ Q s ∧ cbit A₀ S e.1 e.2 = false ∧
      cbit A₀ S e.2 e.1 = false := by
    intro s e; rw [hM₂, mem_filter]
  have hadjQ : ∀ {s e}, (e ∈ Q s ∨ e.swap ∈ Q s) → H.Adj e.1 e.2 := by
    intro s e h
    rcases h with h | h
    · exact hEadj e (hQE s h)
    · exact (hEadj _ (hQE s h)).symm
  have hsymm_ne : ∀ {e e' : V × V}, e ≠ e' → cbit A₀ S e.1 e.2 = true →
      cbit A₀ S e'.1 e'.2 = true → s(e.1, e.2) ≠ s(e'.1, e'.2) := by
    intro e e' hne hb hb' h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (Prod.ext h1 h2)
    · have := (cbit_true hb).1
      have := (cbit_true hb').2.1
      rw [← h1] at this
      contradiction
  -- the hypotheses of `compSys_spec`
  set Tg : Fin k → Finset V := fun s => (M₁ s).image Prod.snd with hTg
  have hTgA : ∀ {s v}, v ∈ Tg s → v ∉ A₀ := by
    intro s v hv
    obtain ⟨e, he, rfl⟩ := mem_image.1 hv
    exact (cbit_true (hM₁mem.1 he).2).2.1
  have hComp : ∀ s, CompHyp H ((A₀ ∪ Tg s)ᶜ) A₀ ∅ (Tg s) (M₁ s) (M₂ s) := by
    intro s
    refine ⟨⟨disjoint_left.2 fun v h1 h2 => (mem_compl.1 h1) (mem_union_left _ h2),
      disjoint_empty_left _, ?_⟩, ?_, ?_, ?_, ?_⟩
    · ext v
      simp only [mem_compl, mem_union, empty_union, not_or, not_not, not_and_or]
      constructor
      · rintro ⟨h1, h2⟩; rcases h1 with h1 | h1 <;> tauto
      · intro hv; exact ⟨Or.inr hv, hTgA hv⟩
    · intro e he
      have h := hM₁mem.1 he
      exact ⟨(cbit_true h.2).1, mem_image_of_mem _ he, hadjQ h.1⟩
    · intro e he e' he' hne
      have h := hM₁mem.1 he
      have h' := hM₁mem.1 he'
      have := hcls s e e' h.1 h'.1 (hsymm_ne hne h.2 h'.2)
      have hb2 : cbit A₀ S e.2 e.1 = false := cbit_false (cbit_true h.2).2.1
      have hb2' : cbit A₀ S e'.2 e'.1 = false := cbit_false (cbit_true h'.2).2.1
      refine ⟨fun h1 => this.1 ?_, fun h2 => this.2.2.2 ?_⟩
      · simp only [hwe1, Prod.mk.injEq]; exact ⟨h1, by rw [h.2, h'.2]⟩
      · simp only [hwe2, Prod.mk.injEq]; exact ⟨h2, by rw [hb2, hb2']⟩
    · intro e he
      have h := hM₂mem.1 he
      have hnT : ∀ x, (x = e.1 ∨ x = e.2) → x ∉ A₀ → x ∉ Tg s := by
        intro x hx hxA hxT
        obtain ⟨f, hf, rfl⟩ := mem_image.1 hxT
        have hf' := hM₁mem.1 hf
        have hne : s(f.1, f.2) ≠ s(e.1, e.2) := by
          intro hfe
          rcases Sym2.eq_iff.1 hfe with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have := hf'.2; rw [h1, h2, h.2.1] at this; exact Bool.false_ne_true this
          · have := hf'.2; rw [h1, h2, h.2.2] at this; exact Bool.false_ne_true this
        have := hcls s f e hf'.1 (Or.inl h.1) hne
        have hbf : cbit A₀ S f.2 f.1 = false := cbit_false hxA
        rcases hx with hx | hx
        · apply this.2.2.1
          simp only [hwe1, hwe2, Prod.mk.injEq]
          exact ⟨hx, by rw [hbf, h.2.1]⟩
        · apply this.2.2.2
          simp only [hwe2, Prod.mk.injEq]
          exact ⟨hx, by rw [hbf, h.2.2]⟩
      have hm : ∀ x, (x = e.1 ∨ x = e.2) → x ∈ (A₀ ∪ Tg s)ᶜ ∪ A₀ := by
        intro x hx
        by_cases hxA : x ∈ A₀
        · exact mem_union_right _ hxA
        · refine mem_union_left _ (mem_compl.2 fun h' => ?_)
          rcases mem_union.1 h' with h' | h'
          · exact hxA h'
          · exact hnT x hx hxA h'
      exact ⟨hm _ (Or.inl rfl), hm _ (Or.inr rfl), hEadj e (hQE s h.1)⟩
    · intro e he e' he' hne
      have h := hM₂mem.1 he
      have h' := hM₂mem.1 he'
      have hne' : s(e.1, e.2) ≠ s(e'.1, e'.2) := by
        intro hs
        rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne (Prod.ext h1 h2)
        · have := orientPairs_orient (hQE s h.1) (hQE s h'.1) hs
          exact hne this
      have := hcls s e e' (Or.inl h.1) (Or.inl h'.1) hne'
      simp only [hwe1, hwe2, ne_eq, Prod.mk.injEq, h.2.1, h.2.2, h'.2.1, h'.2.2, and_true]
        at this
      exact this
  set P : Fin k → Finset (List V) := fun s => compSys (M₁ s) (M₂ s) with hP
  refine ⟨Q, P, hQE, ?_, ?_, fun s => (compSys_spec (hComp s)).1, ?_, ?_⟩
  · -- every edge in exactly one class
    intro p hp
    have hcp : c (φ p) < k := hk1 ▸ hc (φ p) (mem_image_of_mem φ hp)
    refine ⟨⟨c (φ p), hcp⟩, hQmem.2 ⟨hp, rfl⟩, fun s hs => Fin.ext ?_⟩
    exact ((hQmem.1 hs).2).symm
  · -- equitable
    intro s s'
    have hcard : ∀ t : Fin k, #(Q t) = #(cls E' c t.val) := by
      intro t
      rw [hQ]
      simp only [cls, hE', filter_image]
      rw [card_image_of_injective _ hφinj]
    rw [hcard, hcard]
    exact heq s.val (by omega) s'.val (by omega)
  · -- interior vertices in `A₀`
    intro s L hL v hv
    have hspec := (compSys_spec (hComp s)).2 L hL v hv
    rcases mem_union.1 hL with h | h
    · obtain ⟨e, he, rfl⟩ := mem_image.1 h
      have hpl := length_partnerList_le (hComp s).h1m
      unfold compPath at hv
      have hve : v = e.1 ∨ v = e.2 := by
        rcases mem_tail_dropLast_ext (hpl e.1) (hpl e.2) (by simp) hv with h | ⟨-, hh⟩ | ⟨-, hh⟩
        · simp at h
        · simp only [List.head?_cons, Option.some.injEq] at hh
          exact Or.inl hh.symm
        · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hh
          exact Or.inr hh.symm
      have h2 := (hComp s).h2 e he
      have hvm : v ∈ (A₀ ∪ Tg s)ᶜ ∪ A₀ := by
        rcases hve with rfl | rfl
        · exact h2.1
        · exact h2.2.1
      rcases mem_union.1 hvm with h3 | h3
      · exact absurd (by simpa using hspec) (mem_compl.1 h3)
      · exact h3
    · obtain ⟨f, -, rfl⟩ := mem_image.1 h
      simp at hv
  · -- the edges of `P s`
    intro s u v
    have hpl := (hComp s).h1m
    constructor
    · rintro ⟨L, hL, h | h⟩
      · rcases compSys_edge hpl hL h with h' | h' | h'
        · rcases (hM₁mem.1 h').1 with h'' | h''
          · exact Or.inr h''
          · exact Or.inl h''
        · rcases (hM₁mem.1 h').1 with h'' | h''
          · exact Or.inl h''
          · exact Or.inr h''
        · exact Or.inl (hM₂mem.1 h').1
      · rcases compSys_edge hpl hL h with h' | h' | h'
        · rcases (hM₁mem.1 h').1 with h'' | h''
          · exact Or.inl h''
          · exact Or.inr h''
        · rcases (hM₁mem.1 h').1 with h'' | h''
          · exact Or.inr h''
          · exact Or.inl h''
        · exact Or.inr (hM₂mem.1 h').1
    · intro huv
      have key : ∀ x y, (x, y) ∈ Q s → psAdj (P s) x y := by
        intro x y hxy
        by_cases h1 : cbit A₀ S x y = true
        · obtain ⟨L, hL, hL'⟩ := compSys_M₁ (M₂ := M₂ s) hpl
            (hM₁mem.2 ⟨Or.inl hxy, h1⟩)
          exact ⟨L, hL, hL'⟩
        · by_cases h2 : cbit A₀ S y x = true
          · obtain ⟨L, hL, hL'⟩ := compSys_M₁ (M₂ := M₂ s) hpl
              (hM₁mem.2 ⟨Or.inr hxy, h2⟩)
            exact ⟨L, hL, hL'.symm⟩
          · obtain ⟨L, hL, hL'⟩ := compSys_M₂ (M₁ := M₁ s)
              (hM₂mem.2 ⟨hxy, by simpa using h1, by simpa using h2⟩)
            exact ⟨L, hL, Or.inl hL'⟩
      rcases huv with h | h
      · exact key u v h
      · exact (key v u h).symm

end CKLOT
