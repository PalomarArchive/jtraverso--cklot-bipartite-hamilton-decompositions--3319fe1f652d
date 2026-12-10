/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipLemma461Pos
public import CKLOTBipartite.BipGenHamilton
public import CKLOTBipartite.BipBalExtInst

/-!
# Lemma 4.6.1, cluster level (Lemmas 5.5.2, 5.5.3 and 5.4.1 together)

`bip_cyclic_core`: on a vertex set `X = A ∪ B` partitioned into clusters `A_1, …, A_K`,
`B_1, …, B_K` of size `m` (`K` even), with a symmetric relation `R` that is almost complete
between every `A_a` and `B_b` (degrees `≥ δ`), and for every index
`s = (j, τ, w) ∈ Fin (K/2) × [K]⁴ × Fin c` a list `F s` of fictive arcs (the `J*_dir` of a
`τ`-balanced exceptional system: tails in `A_{i₁} ∪ A_{i₂}`, heads in `B_{i₃} ∪ B_{i₄}`, distinct
tails and heads, at most `ℓ` arcs, every vertex a head for at most `U₁` indices), there are
permutations `σ s` of `X` (directed Hamilton cycles, cyclic enumeration `T s`) and head maps
`a s` such that

* every fictive arc `x → y` of `F s` is followed by `y → a s y` with `a s y ∈ A_{i₁}`, and the
  `a s y` appear on `T s` in the order of `F s` (consistency);
* every other arc `u → σ s u` is an `R`-pair between `A` and `B`;
* non-fictive arcs of different indices are different undirected pairs.

Proof: reserves `Hs`, `Hb` (`exists_bip_reserves`), the balanced extensions of Lemma 5.5.3
(`exists_bal_ext`), and for each group `j` Lemma 5.4.1 (`exists_gen_cyclic_hamilton`) in the
cyclic system `C_j` of Lemma 5.5.2 with the arcs of `R − Hs − Hb` along `C_j`.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

universe u

theorem card_filter_le_three {X : Type*} [DecidableEq X] (C : Finset X) (P P₁ P₂ P₃ : X → Prop)
    [DecidablePred P] [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃] (h : ∀ w ∈ C, P w → P₁ w ∨ P₂ w ∨ P₃ w) :
    #(C.filter P) ≤ #(C.filter P₁) + #(C.filter P₂) + #(C.filter P₃) := by
  have hs : C.filter P ⊆ C.filter P₁ ∪ C.filter P₂ ∪ C.filter P₃ := by
    intro w hw
    rw [mem_filter] at hw
    rcases h w hw.1 hw.2 with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hw.1, h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hw.1, h⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨hw.1, h⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  have := card_union_le (C.filter P₁) (C.filter P₂)
  omega

set_option maxHeartbeats 8000000 in
/-- **Lemma 4.6.1 at cluster level.** -/
theorem bip_cyclic_core (K n : ℕ) (hK : 0 < K) (hKe : Even K) (hn : n + 1 = 2 * K)
    (p ε : ℝ) (hp : 0 < p) (hp1 : p ≤ 1 / 16) (hε : 0 < ε) (hε' : ε ≤ 1 / 10240) :
    ∃ N : ℕ, ∀ {X : Type u} [Fintype X] [DecidableEq X] (c m r δ ℓ U₁ : ℕ) (η ρ : ℝ)
      (Acl Bcl : Fin K → Finset X) (R : X → X → Prop)
      (F : Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c → List (X × X)),
      N ≤ m → (∀ i, #(Acl i) = m) → (∀ i, #(Bcl i) = m) →
      (Pairwise fun i j => Disjoint (Acl i) (Acl j)) →
      (Pairwise fun i j => Disjoint (Bcl i) (Bcl j)) → (∀ i j, Disjoint (Acl i) (Bcl j)) →
      (∀ x, (∃ a, x ∈ Acl a) ∨ ∃ b, x ∈ Bcl b) → (∀ u w, R u w → R w u) →
      (∀ a b, ∀ u ∈ Acl a, δ ≤ #((Bcl b).filter (R u ·))) →
      (∀ a b, ∀ w ∈ Bcl b, δ ≤ #((Acl a).filter (R · w))) →
      (∀ s, (F s).Nodup) →
      (∀ s, ∀ e ∈ F s, ∀ e' ∈ F s, (e.1 = e'.1 ∨ e.2 = e'.2) → e = e') →
      (∀ s, ∀ e ∈ F s, (e.1 ∈ Acl s.2.1.1 ∨ e.1 ∈ Acl s.2.1.2.1) ∧
        (e.2 ∈ Bcl s.2.1.2.2.1 ∨ e.2 ∈ Bcl s.2.1.2.2.2)) →
      (∀ s, (F s).length ≤ ℓ) →
      (∀ y, #(univ.filter fun s => ∃ e ∈ F s, e.2 = y) ≤ U₁) →
      m + 4 * r ≤ 2 * δ → U₁ + 3 * ℓ < r →
      2 * r * (4 * (2 * ℓ)) + 2 * (2 * (K / 2 * (K ^ 4 * c)) * (2 * ℓ)) < r * m →
      2 * r ≤ δ → 0 ≤ η → (1 - η) * m ≤ ((δ - 2 * r : ℕ) : ℝ) → η ≤ ε ^ 2 / 16 →
      ((12 * K ^ 3 * c : ℕ) : ℝ) ≤ ε ^ 2 * p * m / 16 → ((4 * ℓ : ℕ) : ℝ) ≤ p * m / 16 →
      η + 2 * p + (2 * ((12 * K ^ 3 * c : ℕ) : ℝ) + 2) / m ≤ ρ / 8 → ρ ≤ 1 / 8 →
      ((K ^ 4 * c : ℕ) : ℝ) ≤ (1 - ρ) * m → 1024 / p ^ 2 ≤ m →
      (ℓ : ℝ) ≤ (p ^ 3 * ε / 32768) ^ 3 * (m / 2) →
      ∃ (σ : Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c → Equiv.Perm X)
        (T : Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c → List X)
        (a : Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c → X → X),
        (∀ s, (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ CycChain (fun u w => σ s u = w) (T s) ∧
          ((F s).map fun e => a s e.2).Sublist (T s)) ∧
        (∀ s, ∀ e ∈ F s, σ s e.1 = e.2 ∧ σ s e.2 = a s e.2 ∧ (∃ i, a s e.2 ∈ Acl i) ∧
          ∀ e' ∈ F s, a s e.2 ≠ e'.1) ∧
        (∀ s, ∀ e ∈ F s, ∀ e' ∈ F s, a s e.2 = a s e'.2 → e = e') ∧
        (∀ s u, (∀ e ∈ F s, e.1 ≠ u) → R u (σ s u) ∧
          (((∃ i, u ∈ Acl i) ∧ ∃ i, σ s u ∈ Bcl i) ∨ ((∃ i, u ∈ Bcl i) ∧ ∃ i, σ s u ∈ Acl i))) ∧
        (∀ s s' u u', s ≠ s' → (∀ e ∈ F s, e.1 ≠ u) → (∀ e ∈ F s', e.1 ≠ u') →
          ¬ (u' = u ∧ σ s' u' = σ s u) ∧ ¬ (u' = σ s u ∧ σ s' u' = u)) := by
  obtain ⟨N, hN⟩ := exists_gen_cyclic_hamilton.{u} n p ε hp hp1 hε hε'
  refine ⟨N, ?_⟩
  intro X _ _ c m r δ ℓ U₁ η ρ Acl Bcl R F hNm hA hB hAA hBB hAB hcov hRs hδA hδB hFnd hFinj hFcl
    hFℓ hFU hres hUr havail h2r hη0 hηδ hηε hPε he₀ hρ hρ8 hq hm hℓ
  -- reserves
  obtain ⟨E1, E2, hE1, hE2, h1U, h1W, h2U, h2W, h12⟩ :=
    exists_bip_reserves R Acl Bcl hA hB hδA hδB hres
  have hE1' : ∀ a b, ∀ p ∈ E1 a b, p.1 ∈ Acl a ∧ p.2 ∈ Bcl b :=
    fun a b p hp => ⟨(hE1 a b p hp).1, (hE1 a b p hp).2.1⟩
  have hE2' : ∀ a b, ∀ p ∈ E2 a b, p.1 ∈ Acl a ∧ p.2 ∈ Bcl b :=
    fun a b p hp => ⟨(hE2 a b p hp).1, (hE2 a b p hp).2.1⟩
  have hresR : ∀ (E : Fin K → Fin K → Finset (X × X)),
      (∀ a b, ∀ p ∈ E a b, p.1 ∈ Acl a ∧ p.2 ∈ Bcl b ∧ R p.1 p.2) →
      ∀ u w, resRel E u w → R u w := by
    intro E hE u w h
    obtain ⟨a, b, h | h⟩ := h
    · exact (hE a b _ h).2.2
    · exact hRs _ _ (hE a b _ h).2.2
  -- index sets
  set eQ := Fintype.equivFin (Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c) with heQ
  have hQv : Fintype.card (Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c) =
      K / 2 * (K ^ 4 * c) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  set SA : Finset X := univ.filter fun x => ∃ a, x ∈ Acl a with hSA
  -- hypotheses of Lemma 5.5.3
  have hEside : ∀ g, ∀ e ∈ (F (eQ.symm g)).toFinset, e.1 ∈ SA ∧ e.2 ∉ SA := by
    intro g e he
    rw [List.mem_toFinset] at he
    obtain ⟨h1, h2⟩ := hFcl _ e he
    refine ⟨mem_filter.2 ⟨mem_univ _, h1.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)⟩, ?_⟩
    rw [mem_filter]
    rintro ⟨-, a', ha'⟩
    rcases h2 with h | h
    · exact disjoint_left.1 (hAB a' _) ha' h
    · exact disjoint_left.1 (hAB a' _) ha' h
  have hU : ∀ y, #(univ.filter fun g => ∃ e ∈ (F (eQ.symm g)).toFinset, e.2 = y) ≤ U₁ := by
    intro y
    have : #(univ.filter fun g => ∃ e ∈ (F (eQ.symm g)).toFinset, e.2 = y) =
        #(univ.filter fun s => ∃ e ∈ F s, e.2 = y) := by
      refine card_equiv eQ.symm fun g => ?_
      simp
    rw [this]; exact hFU y
  have hcand : ∀ g (t₁ t₂ : Fin (n + 1)),
      ((∃ a, labN hn (eQ.symm g).1 t₁ = Sum.inl a) ↔ ¬ ∃ a, labN hn (eQ.symm g).1 t₂ = Sum.inl a) →
      ∀ W : Finset X, #W ≤ 4 * (2 * ℓ) → ∀ U : Finset (X × X),
        #U ≤ 2 * Fintype.card (Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c) * (2 * ℓ) →
      ∃ f : X × X, f.1 ∈ clN hn Acl Bcl (eQ.symm g).1 t₁ ∧ f.2 ∈ clN hn Acl Bcl (eQ.symm g).1 t₂ ∧
        resRel E2 f.1 f.2 ∧ f.1 ∉ W ∧ f.2 ∉ W ∧ f ∉ U := by
    intro g t₁ t₂ hs W hW U hU'
    rw [hQv] at hU'
    rcases opp_labels hs with ⟨a, b, h2, h1⟩ | ⟨a, b, h2, h1⟩
    · obtain ⟨q, hq, k1, k2, k3, k4⟩ :=
        exists_avail_pair (hA a) (hE2' a b) (h2U a b) (h2W a b) havail W hW U hU'
      refine ⟨q.swap, ?_, ?_, ⟨a, b, Or.inr (by simpa using hq)⟩, k2, k1, k4⟩
      · show q.2 ∈ Sum.elim Acl Bcl (labN hn _ t₁)
        rw [h1]; exact (hE2' a b q hq).2
      · show q.1 ∈ Sum.elim Acl Bcl (labN hn _ t₂)
        rw [h2]; exact (hE2' a b q hq).1
    · obtain ⟨q, hq, k1, k2, k3, k4⟩ :=
        exists_avail_pair (hA a) (hE2' a b) (h2U a b) (h2W a b) havail W hW U hU'
      refine ⟨q, ?_, ?_, ⟨a, b, Or.inl hq⟩, k1, k2, k3⟩
      · show q.1 ∈ Sum.elim Acl Bcl (labN hn _ t₁)
        rw [h1]; exact (hE2' a b q hq).1
      · show q.2 ∈ Sum.elim Acl Bcl (labN hn _ t₂)
        rw [h2]; exact (hE2' a b q hq).2
  -- Lemma 5.5.3
  obtain ⟨a, bal, ha1, ha2, hb1, hb2, hq1, hq2, hq3, hq4, hrk, hnt, hclu⟩ :=
    exists_bal_ext (Q := Fintype.card (Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c))
      (k := n + 1) (fun g => clN hn Acl Bcl (eQ.symm g).1)
      (fun g => posN hn Acl Bcl (eQ.symm g).1)
      (fun g v => mem_clN_posN hn (hcov v))
      (fun g => clN_disjoint hn hAA hBB hAB _) SA
      (fun g t => ∃ a, labN hn (eQ.symm g).1 t = Sum.inl a)
      (fun g t v hv => by
        rw [hSA, mem_filter]
        simp only [mem_univ, true_and]
        exact side_of_mem hn hAA hBB hAB hv)
      (fun g t => side_rot hn _ t)
      (fun g => (F (eQ.symm g)).toFinset) (fun g => Acl (eQ.symm g).2.1.1) (resRel E1) (resRel E2)
      ℓ U₁ r (2 * Fintype.card (Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c) * (2 * ℓ))
      hEside
      (fun g e he e' he' h => hFinj _ e (List.mem_toFinset.1 he) e' (List.mem_toFinset.1 he')
        (Or.inl h))
      (fun g e he e' he' h => hFinj _ e (List.mem_toFinset.1 he) e' (List.mem_toFinset.1 he')
        (Or.inr h))
      (fun g x hx => mem_filter.2 ⟨mem_univ _, _, hx⟩)
      (fun g => (List.toFinset_card_le _).trans (hFℓ _))
      (fun g e he => by
        obtain ⟨-, h2⟩ := hFcl _ e (List.mem_toFinset.1 he)
        rcases h2 with h | h
        · exact (card_resRel_B hAA hBB hAB hE1' h1W _ h).ge
        · exact (card_resRel_B hAA hBB hAB hE1' h1W _ h).ge)
      hU hUr hcand le_rfl
  -- restatements for the indices `s`
  have sa1 : ∀ s, ∀ e ∈ F s, a (eQ s) e.2 ∈ Acl s.2.1.1 ∧ resRel E1 e.2 (a (eQ s) e.2) ∧
      ∀ e' ∈ F s, a (eQ s) e.2 ≠ e'.1 ∧ a (eQ s) e.2 ≠ e'.2 := by
    intro s e he
    have := ha1 (eQ s) e (by simpa using he)
    simp only [Equiv.symm_apply_apply, List.mem_toFinset] at this
    exact this
  have sa2 : ∀ s s', s ≠ s' → ∀ e ∈ F s, ∀ e' ∈ F s', e.2 = e'.2 →
      a (eQ s) e.2 ≠ a (eQ s') e'.2 := by
    intro s s' hss e he e' he' h
    exact ha2 (eQ s) (eQ s') (eQ.injective.ne hss) e (by simpa using he) e' (by simpa using he') h
  have sb1 : ∀ s, ∀ d ∈ headExt (F s).toFinset (a (eQ s)),
      resRel E2 (bal (eQ s) d).1 (bal (eQ s) d).2 := by
    intro s d hd
    exact hb1 (eQ s) d (by simpa using hd)
  have sb2 : ∀ s s', s ≠ s' → ∀ d ∈ headExt (F s).toFinset (a (eQ s)),
      ∀ d' ∈ headExt (F s').toFinset (a (eQ s')),
      bal (eQ s) d ≠ bal (eQ s') d' ∧ bal (eQ s) d ≠ (bal (eQ s') d').swap := by
    intro s s' hss d hd d' hd'
    exact hb2 (eQ s) (eQ s') (eQ.injective.ne hss) d (by simpa using hd) d' (by simpa using hd')
  have sq1 : ∀ s, ∀ q ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)),
      ∀ q' ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)), q.1 = q'.1 → q = q' := by
    intro s q hq q' hq'
    exact hq1 (eQ s) q (by simpa using hq) q' (by simpa using hq')
  have sq2 : ∀ s, ∀ q ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)),
      ∀ q' ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)), q.2 = q'.2 → q = q' := by
    intro s q hq q' hq'
    exact hq2 (eQ s) q (by simpa using hq) q' (by simpa using hq')
  have sq3 : ∀ s, ∀ q ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)), q.1 ≠ q.2 := by
    intro s q hq
    exact hq3 (eQ s) q (by simpa using hq)
  have sq4 : ∀ s t, #((balExt (F s).toFinset (a (eQ s)) (bal (eQ s))).filter
        (·.1 ∈ clN hn Acl Bcl s.1 t)) =
      #((balExt (F s).toFinset (a (eQ s)) (bal (eQ s))).filter
        (·.2 ∈ clN hn Acl Bcl s.1 (finRotate (n + 1) t))) := by
    intro s t
    simpa using hq4 (eQ s) t
  have srk : ∀ s, ∃ rk : X → ℕ, ∀ q ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)),
      rk q.2 < rk q.1 := by
    intro s
    simpa using hrk (eQ s)
  have snt : ∀ s, ∀ e ∈ F s, ∀ q ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)),
      q.1 ≠ a (eQ s) e.2 := by
    intro s e he q hq
    exact hnt (eQ s) e (by simpa using he) q (by simpa using hq)
  have sclu : ∀ s, ∀ q ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)), ∀ t,
      (q.1 ∈ clN hn Acl Bcl s.1 t ∨ q.2 ∈ clN hn Acl Bcl s.1 t) →
      ∃ v, (v ∈ Acl s.2.1.1 ∨ ∃ e ∈ F s, v = e.1 ∨ v = e.2) ∧
        nearR t (posN hn Acl Bcl s.1 v) := by
    intro s q hq t ht
    have := hclu (eQ s) q (by simpa using hq) t (by simpa using ht)
    simpa [nearR] using this
  -- head arcs are arcs of the balanced extension
  have hmemE : ∀ s, ∀ e ∈ F s, e ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)) :=
    fun s e he => mem_balExt.2 (Or.inl (mem_headExt.2 (Or.inl (List.mem_toFinset.2 he))))
  have hmemH : ∀ s, ∀ e ∈ F s, (e.2, a (eQ s) e.2) ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)) :=
    fun s e he => mem_balExt.2 (Or.inl (mem_headExt.2 (Or.inr ⟨e, List.mem_toFinset.2 he, rfl⟩)))
  have hainj : ∀ s, ∀ e ∈ F s, ∀ e' ∈ F s, a (eQ s) e.2 = a (eQ s) e'.2 → e = e' := by
    intro s e he e' he' h
    have := sq2 s _ (hmemH s e he) _ (hmemH s e' he') h
    exact hFinj s e he e' he' (Or.inr (Prod.ext_iff.1 this).1)
  -- position of a vertex of a labelled cluster
  have hposL : ∀ (j : ℕ) (v : X) (l : Fin K ⊕ Fin K), v ∈ Sum.elim Acl Bcl l →
      posN hn Acl Bcl j v = posL hn j l :=
    fun j v l h => posN_eq hn hAA hBB hAB ((mem_clN_posL hn).2 h)
  -- degrees between consecutive clusters
  set R' : X → X → Prop := fun x y => R x y ∧ ¬ resRel E1 x y ∧ ¬ resRel E2 x y with hR'
  have hR's : ∀ x y, R' x y → R' y x := fun x y h =>
    ⟨hRs _ _ h.1, fun h' => h.2.1 h'.symm, fun h' => h.2.2 h'.symm⟩
  have hdegcl : ∀ (j : ℕ) (t t' : Fin (n + 1)),
      ((∃ a, labN hn j t' = Sum.inl a) ↔ ¬ ∃ a, labN hn j t = Sum.inl a) →
      ∀ x ∈ clN hn Acl Bcl j t, (1 - η) * m ≤ (#((clN hn Acl Bcl j t').filter (R' x ·)) : ℝ) ∧
        (#((clN hn Acl Bcl j t').filter (R' x ·)) : ℝ) ≤ m := by
    intro j t t' hs x hx
    have ho := opp_labels hs
    obtain ⟨d1, -⟩ := deg_opp hAA hBB hAB hRs hδA hδB hE1' h1U h1W ho hx
    obtain ⟨-, d2⟩ := deg_opp hAA hBB hAB hRs (δ := δ) hδA hδB hE1' h1U h1W ho hx
    obtain ⟨-, d3⟩ := deg_opp hAA hBB hAB hRs (δ := δ) hδA hδB hE2' h2U h2W ho hx
    have h3 := card_filter_le_three (Sum.elim Acl Bcl (labN hn j t')) (R x ·) (R' x ·)
      (resRel E1 x ·) (resRel E2 x ·) (fun w _ hw => by
        by_cases k1 : resRel E1 x w
        · exact Or.inr (Or.inl k1)
        by_cases k2 : resRel E2 x w
        · exact Or.inr (Or.inr k2)
        exact Or.inl ⟨hw, k1, k2⟩)
    have hcm : #(clN hn Acl Bcl j t') = m := by
      unfold clN
      rcases labN hn j t' with a | b
      · exact hA a
      · exact hB b
    constructor
    · have : δ - 2 * r ≤ #((Sum.elim Acl Bcl (labN hn j t')).filter (R' x ·)) := by
        omega
      exact hηδ.trans (by exact_mod_cast this)
    · have := card_filter_le (clN hn Acl Bcl j t') (R' x ·)
      rw [hcm] at this
      exact_mod_cast this
  -- the groups
  set eqc := Fintype.equivFin ((Fin K × Fin K × Fin K × Fin K) × Fin c) with heqc
  have hqv : Fintype.card ((Fin K × Fin K × Fin K × Fin K) × Fin c) = K ^ 4 * c := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  have hgrp : ∀ j : Fin (K / 2), ∃ τ : Fin (Fintype.card ((Fin K × Fin K × Fin K × Fin K) × Fin c)) →
      Equiv.Perm X, ∃ T' : Fin (Fintype.card ((Fin K × Fin K × Fin K × Fin K) × Fin c)) → List X,
      (∀ i, (T' i).Nodup ∧ (∀ v, v ∈ T' i) ∧ CycChain (fun u w => τ i u = w) (T' i) ∧
        ((F (j, eqc.symm i)).map fun e => a (eQ (j, eqc.symm i)) e.2).Sublist (T' i)) ∧
      (∀ i x y, (τ i).SameCycle x y) ∧
      (∀ i, ∀ q ∈ balExt (F (j, eqc.symm i)).toFinset (a (eQ (j, eqc.symm i)))
        (bal (eQ (j, eqc.symm i))), τ i q.1 = q.2) ∧
      (∀ i x, (∀ q ∈ balExt (F (j, eqc.symm i)).toFinset (a (eQ (j, eqc.symm i)))
        (bal (eQ (j, eqc.symm i))), q.1 ≠ x) → grpN hn Acl Bcl j R' x (τ i x)) ∧
      (∀ i i' x, i ≠ i' → (∀ q ∈ balExt (F (j, eqc.symm i)).toFinset (a (eQ (j, eqc.symm i)))
        (bal (eQ (j, eqc.symm i))), q.1 ≠ x) →
        (∀ q ∈ balExt (F (j, eqc.symm i')).toFinset (a (eQ (j, eqc.symm i')))
        (bal (eQ (j, eqc.symm i'))), q.1 ≠ x) → τ i x ≠ τ i' x) := by
    intro j
    refine hN m _ (12 * K ^ 3 * c) (4 * ℓ) 0 η ρ (clN hn Acl Bcl j) (grpN hn Acl Bcl j R')
      (fun i => balExt (F (j, eqc.symm i)).toFinset (a (eQ (j, eqc.symm i)))
        (bal (eQ (j, eqc.symm i))))
      (fun i => MsN hn j (eqc.symm i).1) (fun i => posL hn j (Sum.inl (eqc.symm i).1.1))
      hNm ?_ (clN_disjoint hn hAA hBB hAB j) (fun x => exists_clN hn (hcov x))
      (fun x y h => h.2) ?_ ?_ ?_ (fun i => srk _) ?_ ?_ ?_ ?_ ?_ le_rfl hη0 (by linarith) hPε
      he₀ (by simpa using hρ) hρ8 ?_ hm _ ?_ ?_ ?_
    · intro t
      unfold clN
      rcases labN hn j t with a | b
      · exact hA a
      · exact hB b
    · -- out-degrees
      intro t x hx
      have hc : (clN hn Acl Bcl j (finRotate (n + 1) t)).filter (grpN hn Acl Bcl j R' x ·) =
          (clN hn Acl Bcl j (finRotate (n + 1) t)).filter (R' x ·) :=
        filter_congr fun w hw => ⟨fun h => h.1, fun h => ⟨h, t, hx, hw⟩⟩
      rw [hc]
      obtain ⟨k1, k2⟩ := hdegcl j t _ (side_rot hn j t) x hx
      constructor
      · simpa using k1
      · have : (m : ℝ) ≤ (1 - 0 + η) * m := by nlinarith
        linarith
    · -- in-degrees
      intro t y hy
      have hc : (clN hn Acl Bcl j t).filter (grpN hn Acl Bcl j R' · y) =
          (clN hn Acl Bcl j t).filter (R' y ·) :=
        filter_congr fun w hw => ⟨fun h => hR's _ _ h.1, fun h => ⟨hR's _ _ h, t, hw, hy⟩⟩
      rw [hc]
      have hs : (∃ a, labN hn j t = Sum.inl a) ↔
          ¬ ∃ a, labN hn j (finRotate (n + 1) t) = Sum.inl a := by
        exact ⟨fun h h' => (side_rot hn j t).1 h' h,
          fun h => by_contra fun hX => h ((side_rot hn j t).2 hX)⟩
      obtain ⟨k1, k2⟩ := hdegcl j _ t hs y hy
      constructor
      · simpa using k1
      · have : (m : ℝ) ≤ (1 - 0 + η) * m := by nlinarith
        linarith
    · exact ⟨fun i => sq1 _, fun i => sq2 _, fun i => sq3 _, fun i t => sq4 _ t⟩
    · intro i
      exact mem_filter.2 ⟨mem_univ _, Sum.inl (eqc.symm i).1.1, by simp [quadLabs], Or.inl rfl⟩
    · -- tails of the path sequences
      intro i q hq t ht
      obtain ⟨v, hv, hnr⟩ := sclu _ q hq t (Or.inl ht)
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have hF := hFcl (j, eqc.symm i)
      rcases hv with hv | ⟨e, he, rfl | rfl⟩
      · exact ⟨Sum.inl (eqc.symm i).1.1, by simp [quadLabs], by rwa [← hposL j v (Sum.inl (eqc.symm i).1.1) hv]⟩
      · rcases (hF e he).1 with h | h
        · exact ⟨Sum.inl (eqc.symm i).1.1, by simp [quadLabs], by rwa [← hposL j _ _ h]⟩
        · exact ⟨Sum.inl (eqc.symm i).1.2.1, by simp [quadLabs], by rwa [← hposL j _ _ h]⟩
      · rcases (hF e he).2 with h | h
        · exact ⟨Sum.inr (eqc.symm i).1.2.2.1, by simp [quadLabs], by rwa [← hposL j _ _ h]⟩
        · exact ⟨Sum.inr (eqc.symm i).1.2.2.2, by simp [quadLabs], by rwa [← hposL j _ _ h]⟩
    · -- heads of the path sequences
      intro i q hq t ht
      obtain ⟨v, hv, hnr⟩ := sclu _ q hq t (Or.inr ht)
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have hF := hFcl (j, eqc.symm i)
      rcases hv with hv | ⟨e, he, rfl | rfl⟩
      · exact ⟨Sum.inl (eqc.symm i).1.1, by simp [quadLabs], by rwa [← hposL j v (Sum.inl (eqc.symm i).1.1) hv]⟩
      · rcases (hF e he).1 with h | h
        · exact ⟨Sum.inl (eqc.symm i).1.1, by simp [quadLabs], by rwa [← hposL j _ _ h]⟩
        · exact ⟨Sum.inl (eqc.symm i).1.2.1, by simp [quadLabs], by rwa [← hposL j _ _ h]⟩
      · rcases (hF e he).2 with h | h
        · exact ⟨Sum.inr (eqc.symm i).1.2.2.1, by simp [quadLabs], by rwa [← hposL j _ _ h]⟩
        · exact ⟨Sum.inr (eqc.symm i).1.2.2.2, by simp [quadLabs], by rwa [← hposL j _ _ h]⟩
    · -- at most `12 K³ c` path sequences near any cluster
      intro t
      have : #(univ.filter fun i : Fin (Fintype.card ((Fin K × Fin K × Fin K × Fin K) × Fin c)) =>
          t ∈ MsN hn j (eqc.symm i).1) =
          #(univ.filter fun s : (Fin K × Fin K × Fin K × Fin K) × Fin c => t ∈ MsN hn j s.1) := by
        refine card_equiv eqc.symm fun i => ?_
        simp
      rw [this]
      exact card_filter_MsN_le hn j t
    · intro i t
      refine (card_filter_le _ _).trans ((card_balExt_le _ _ _).trans ?_)
      have := (List.toFinset_card_le (F (j, eqc.symm i))).trans (hFℓ (j, eqc.symm i))
      omega
    · rw [hqv]; simpa using hq
    · intro i
      refine List.Nodup.map_on (fun e he e' he' h => hainj _ e he e' he' h) (hFnd _)
    · intro i x hx
      rw [List.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx
      refine ⟨(mem_clN_posL hn).2 (sa1 _ e he).1, fun q hq => snt _ e he q hq⟩
    · intro i
      rw [List.length_map]
      exact (Nat.cast_le.2 (hFℓ _)).trans hℓ
  choose τ T' hT1 hT2 hT3 hT4 hT5 using hgrp
  -- the final data
  have hs_eq : ∀ s : Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c,
      (s.1, eqc.symm (eqc s.2)) = s := fun s => by simp
  -- arcs along `C_j` cross the sides
  have hcross : ∀ (j : ℕ) u w, grpN hn Acl Bcl j R' u w →
      ((∃ i, u ∈ Acl i) ∧ ∃ i, w ∈ Bcl i) ∨ ((∃ i, u ∈ Bcl i) ∧ ∃ i, w ∈ Acl i) := by
    intro j u w h
    obtain ⟨-, t, h1, h2⟩ := h
    unfold clN at h1 h2
    rcases opp_labels (side_rot hn j t) with ⟨a, b, e1, e2⟩ | ⟨a, b, e1, e2⟩
    · rw [e1] at h1; rw [e2] at h2
      exact Or.inl ⟨⟨a, h1⟩, ⟨b, h2⟩⟩
    · rw [e1] at h1; rw [e2] at h2
      exact Or.inr ⟨⟨b, h1⟩, ⟨a, h2⟩⟩
  -- the three kinds of non-fictive arcs
  have hkind : ∀ s u y, (∀ e ∈ F s, e.1 ≠ u) → τ s.1 (eqc s.2) u = y →
      (resRel E1 u y ∧ ∃ e ∈ F s, u = e.2 ∧ y = a (eQ s) e.2) ∨
      (resRel E2 u y ∧ ∃ d ∈ headExt (F s).toFinset (a (eQ s)),
        (u, y) = bal (eQ s) d) ∨
      (grpN hn Acl Bcl s.1 R' u y ∧ τ s.1 (eqc s.2) u = y ∧
        ∀ q ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)), q.1 ≠ u) := by
    intro s u y hu hy
    subst hy
    have k3 := hT3 s.1 (eqc s.2)
    rw [hs_eq] at k3
    have k4 := hT4 s.1 (eqc s.2)
    rw [hs_eq] at k4
    by_cases ht : ∃ q ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)), q.1 = u
    · obtain ⟨q, hq, rfl⟩ := ht
      have hτ := k3 q hq
      rcases mem_balExt.1 hq with hq' | ⟨d, hd, rfl⟩
      · rcases mem_headExt.1 hq' with hq'' | ⟨e, he, rfl⟩
        · exact absurd rfl (hu q (List.mem_toFinset.1 hq''))
        · left
          have he' := List.mem_toFinset.1 he
          rw [hτ]
          exact ⟨(sa1 s e he').2.1, e, he', rfl, rfl⟩
      · right; left
        rw [hτ]
        exact ⟨sb1 s d hd, d, hd, rfl⟩
    · push Not at ht
      right; right
      exact ⟨k4 u ht, rfl, ht⟩
  -- same orientation
  have hdis : ∀ s s' x y, s ≠ s' →
      ((resRel E1 x y ∧ ∃ e ∈ F s, x = e.2 ∧ y = a (eQ s) e.2) ∨
        (resRel E2 x y ∧ ∃ d ∈ headExt (F s).toFinset (a (eQ s)), (x, y) = bal (eQ s) d) ∨
        (grpN hn Acl Bcl s.1 R' x y ∧ τ s.1 (eqc s.2) x = y ∧
          ∀ q ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)), q.1 ≠ x)) →
      ((resRel E1 x y ∧ ∃ e ∈ F s', x = e.2 ∧ y = a (eQ s') e.2) ∨
        (resRel E2 x y ∧ ∃ d ∈ headExt (F s').toFinset (a (eQ s')), (x, y) = bal (eQ s') d) ∨
        (grpN hn Acl Bcl s'.1 R' x y ∧ τ s'.1 (eqc s'.2) x = y ∧
          ∀ q ∈ balExt (F s').toFinset (a (eQ s')) (bal (eQ s')), q.1 ≠ x)) → False := by
    intro s s' x y hss k k'
    rcases k with ⟨r1, e, he, hx, hy⟩ | ⟨r2, d, hd, hb⟩ | ⟨g, hτ, hnt⟩ <;>
      rcases k' with ⟨r1', e', he', hx', hy'⟩ | ⟨r2', d', hd', hb'⟩ | ⟨g', hτ', hnt'⟩
    · exact sa2 s s' hss e he e' he' (hx.symm.trans hx') (hy.symm.trans hy')
    · exact resRel_disjoint hAA hBB hAB hE1' hE2' h12 r1 r2'
    · exact g'.1.2.1 r1
    · exact resRel_disjoint hAA hBB hAB hE1' hE2' h12 r1' r2
    · exact (sb2 s s' hss d hd d' hd').1 (hb.symm.trans hb')
    · exact g'.1.2.2 r2
    · exact g.1.2.1 r1'
    · exact g.1.2.2 r2'
    · obtain ⟨j, w⟩ := s
      obtain ⟨j', w'⟩ := s'
      by_cases hj : j = j'
      · subst hj
        have hw : w ≠ w' := fun h => hss (by rw [h])
        have := hT5 j (eqc w) (eqc w') x (eqc.injective.ne hw) (by simpa using hnt)
          (by simpa using hnt')
        exact this (hτ.trans hτ'.symm)
      · have hj1 := j.2
        have hj2 := j'.2
        have := grpRel_unique hAA hBB hAB (j := (j : ℕ)) (j' := (j' : ℕ)) (by omega) (by omega)
          (grpRel_of_grpN hn hAA hBB hAB g) (grpRel_of_grpN hn hAA hBB hAB g')
        exact hj (Fin.ext this)
  -- opposite orientation
  have hdis' : ∀ s s' x y, s ≠ s' →
      ((resRel E1 x y ∧ ∃ e ∈ F s, x = e.2 ∧ y = a (eQ s) e.2) ∨
        (resRel E2 x y ∧ ∃ d ∈ headExt (F s).toFinset (a (eQ s)), (x, y) = bal (eQ s) d) ∨
        (grpN hn Acl Bcl s.1 R' x y ∧ τ s.1 (eqc s.2) x = y ∧
          ∀ q ∈ balExt (F s).toFinset (a (eQ s)) (bal (eQ s)), q.1 ≠ x)) →
      ((resRel E1 y x ∧ ∃ e ∈ F s', y = e.2 ∧ x = a (eQ s') e.2) ∨
        (resRel E2 y x ∧ ∃ d ∈ headExt (F s').toFinset (a (eQ s')), (y, x) = bal (eQ s') d) ∨
        (grpN hn Acl Bcl s'.1 R' y x ∧ τ s'.1 (eqc s'.2) y = x ∧
          ∀ q ∈ balExt (F s').toFinset (a (eQ s')) (bal (eQ s')), q.1 ≠ y)) → False := by
    intro s s' x y hss k k'
    rcases k with ⟨r1, e, he, hx, hy⟩ | ⟨r2, d, hd, hb⟩ | ⟨g, hτ, hnt⟩ <;>
      rcases k' with ⟨r1', e', he', hx', hy'⟩ | ⟨r2', d', hd', hb'⟩ | ⟨g', hτ', hnt'⟩
    · have k1 : y ∈ Acl s.2.1.1 := by rw [hy]; exact (sa1 s e he).1
      rcases (hFcl s' e' he').2 with h | h
      · exact disjoint_left.1 (hAB _ _) k1 (hx' ▸ h)
      · exact disjoint_left.1 (hAB _ _) k1 (hx' ▸ h)
    · exact resRel_disjoint hAA hBB hAB hE1' hE2' h12 r1 r2'.symm
    · exact g'.1.2.1 r1.symm
    · exact resRel_disjoint hAA hBB hAB hE1' hE2' h12 r1'.symm r2
    · refine (sb2 s s' hss d hd d' hd').2 ?_
      rw [← hb, ← hb']; rfl
    · exact g'.1.2.2 r2.symm
    · exact g.1.2.1 r1'.symm
    · exact g.1.2.2 r2'.symm
    · exact grpRel_antisymm hKe hAA hBB hAB (grpRel_of_grpN hn hAA hBB hAB g)
        (grpRel_of_grpN hn hAA hBB hAB g')
  -- conclusions
  refine ⟨fun s => τ s.1 (eqc s.2), fun s => T' s.1 (eqc s.2), fun s => a (eQ s), ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    have := hT1 s.1 (eqc s.2)
    rw [hs_eq] at this
    exact this
  · intro s e he
    have k1 := hT3 s.1 (eqc s.2)
    rw [hs_eq] at k1
    exact ⟨k1 _ (hmemE s e he), k1 _ (hmemH s e he), ⟨_, (sa1 s e he).1⟩,
      fun e' he' => ((sa1 s e he).2.2 e' he').1⟩
  · exact hainj
  · intro s u hu
    rcases hkind s u _ hu rfl with ⟨r1, e, he, hx, hy⟩ | ⟨r2, -⟩ | ⟨g, -, -⟩
    · refine ⟨hresR E1 hE1 _ _ r1, Or.inr ⟨?_, ?_⟩⟩
      · rw [hx]; exact (hFcl s e he).2.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
      · rw [hy]; exact ⟨_, (sa1 s e he).1⟩
    · exact ⟨hresR E2 hE2 _ _ r2, resRel_sides hE2' r2⟩
    · exact ⟨g.1.1, hcross _ _ _ g⟩
  · intro s s' u u' hss hu hu'
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, h2⟩
      exact hdis s s' u' _ hss (hkind s u' _ hu rfl) (hkind s' u' _ hu' h2)
    · rintro ⟨rfl, h2⟩
      exact hdis' s s' u _ hss (hkind s u _ hu rfl) (hkind s' _ _ hu' h2)

end CKLOT
