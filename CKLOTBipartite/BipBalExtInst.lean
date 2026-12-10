/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipBalLocal
public import CKLOTBipartite.BipGenFactors

/-!
# Lemma 5.5.3: balanced extensions of `J*_dir` (assembly of the greedy steps)

Every index `s` comes with its own cycle of clusters `cl s : Fin k → Finset X` (the cycle `C_j` of
the group of `s`), with `pos s v` the position of the cluster of `v`, and a two-colouring `side`
of the positions (`A`-clusters / `B`-clusters) that alternates along the cycle. `E s` is the
fictive matching `J*_dir` (arcs from the `A`-side to the `B`-side), `Tg s` the target cluster
`A_{i₁}`.

`exists_bal_ext` (Lemma 5.5.3): there are head arcs `y → a s y` of `Hs` (`exists_head_matchings`)
and balancing arcs `bal s d` of `Hb` (`exists_balancing`, from the cluster at position
`pos(d.2) − 1` to the cluster at position `pos(d.1) + 1`) such that

  `PS s = D s ∪ bal(D s)`,  `D s = E s ∪ {(y, a s y)}`,

is a general path sequence for `cl s` (distinct tails and heads, no loops, locally balanced,
`balanced_union_bal`) with a rank function, of size `≤ 4ℓ`, whose arcs only meet clusters at
positions `p, p ± 1` of the clusters of `V(E s) ∪ Tg s`.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The fictive arcs together with the head arcs `y → a y`. -/
def headExt (E : Finset (X × X)) (a : X → X) : Finset (X × X) :=
  E ∪ E.image fun e => (e.2, a e.2)

/-- The balanced extension `D ∪ bal(D)`. -/
def balExt (E : Finset (X × X)) (a : X → X) (bal : X × X → X × X) : Finset (X × X) :=
  headExt E a ∪ (headExt E a).image bal

theorem mem_headExt {E : Finset (X × X)} {a : X → X} {p : X × X} :
    p ∈ headExt E a ↔ p ∈ E ∨ ∃ e ∈ E, p = (e.2, a e.2) := by
  unfold headExt
  rw [mem_union, mem_image]
  exact or_congr Iff.rfl ⟨fun ⟨e, he, h⟩ => ⟨e, he, h.symm⟩, fun ⟨e, he, h⟩ => ⟨e, he, h.symm⟩⟩

theorem mem_balExt {E : Finset (X × X)} {a : X → X} {bal : X × X → X × X} {p : X × X} :
    p ∈ balExt E a bal ↔ p ∈ headExt E a ∨ ∃ d ∈ headExt E a, p = bal d := by
  unfold balExt
  rw [mem_union, mem_image]
  exact or_congr Iff.rfl ⟨fun ⟨e, he, h⟩ => ⟨e, he, h.symm⟩, fun ⟨e, he, h⟩ => ⟨e, he, h.symm⟩⟩

theorem card_headExt_le (E : Finset (X × X)) (a : X → X) : #(headExt E a) ≤ 2 * #E := by
  unfold headExt
  have := card_union_le E (E.image fun e => (e.2, a e.2))
  have := (card_image_le : #(E.image fun e => (e.2, a e.2)) ≤ #E)
  omega

theorem card_balExt_le (E : Finset (X × X)) (a : X → X) (bal : X × X → X × X) :
    #(balExt E a bal) ≤ 4 * #E := by
  unfold balExt
  have := card_union_le (headExt E a) ((headExt E a).image bal)
  have := (card_image_le : #((headExt E a).image bal) ≤ #(headExt E a))
  have := card_headExt_le E a
  omega

set_option maxHeartbeats 1600000 in
/-- **Lemma 5.5.3** (balanced extensions of the `J*_dir`, all groups at once). -/
theorem exists_bal_ext {Q k : ℕ} (cl : Fin Q → Fin k → Finset X) (pos : Fin Q → X → Fin k)
    (hpos : ∀ s v, v ∈ cl s (pos s v))
    (hdisj : ∀ s, Pairwise fun a b => Disjoint (cl s a) (cl s b))
    (SA : Finset X) (side : Fin Q → Fin k → Prop)
    (hside : ∀ s t v, v ∈ cl s t → (v ∈ SA ↔ side s t))
    (halt : ∀ s t, side s (finRotate k t) ↔ ¬ side s t)
    (E : Fin Q → Finset (X × X)) (Tg : Fin Q → Finset X) (Hs Hb : X → X → Prop) (ℓ U₁ δ₁ u : ℕ)
    (hEside : ∀ s, ∀ e ∈ E s, e.1 ∈ SA ∧ e.2 ∉ SA)
    (hEinj1 : ∀ s, ∀ e ∈ E s, ∀ e' ∈ E s, e.1 = e'.1 → e = e')
    (hEinj2 : ∀ s, ∀ e ∈ E s, ∀ e' ∈ E s, e.2 = e'.2 → e = e')
    (hTg : ∀ s, Tg s ⊆ SA) (hEℓ : ∀ s, #(E s) ≤ ℓ)
    (hdeg : ∀ s, ∀ e ∈ E s, δ₁ ≤ #((Tg s).filter (Hs e.2 ·)))
    (hU : ∀ y, #(univ.filter fun s => ∃ e ∈ E s, e.2 = y) ≤ U₁) (hnum : U₁ + 3 * ℓ < δ₁)
    (hcand : ∀ s t₁ t₂, (side s t₁ ↔ ¬ side s t₂) → ∀ W : Finset X, #W ≤ 4 * (2 * ℓ) →
      ∀ U : Finset (X × X), #U ≤ u →
      ∃ f : X × X, f.1 ∈ cl s t₁ ∧ f.2 ∈ cl s t₂ ∧ Hb f.1 f.2 ∧ f.1 ∉ W ∧ f.2 ∉ W ∧ f ∉ U)
    (hu : 2 * Q * (2 * ℓ) ≤ u) :
    ∃ (a : Fin Q → X → X) (bal : Fin Q → X × X → X × X),
      -- head arcs
      (∀ s, ∀ e ∈ E s, a s e.2 ∈ Tg s ∧ Hs e.2 (a s e.2) ∧
        ∀ e' ∈ E s, a s e.2 ≠ e'.1 ∧ a s e.2 ≠ e'.2) ∧
      (∀ s s', s ≠ s' → ∀ e ∈ E s, ∀ e' ∈ E s', e.2 = e'.2 → a s e.2 ≠ a s' e'.2) ∧
      -- balancing arcs
      (∀ s, ∀ d ∈ headExt (E s) (a s), Hb (bal s d).1 (bal s d).2) ∧
      (∀ s s', s ≠ s' → ∀ d ∈ headExt (E s) (a s), ∀ d' ∈ headExt (E s') (a s'),
        bal s d ≠ bal s' d' ∧ bal s d ≠ (bal s' d').swap) ∧
      -- `PS s` is a general path sequence for `cl s`
      (∀ s, ∀ p ∈ balExt (E s) (a s) (bal s), ∀ p' ∈ balExt (E s) (a s) (bal s),
        p.1 = p'.1 → p = p') ∧
      (∀ s, ∀ p ∈ balExt (E s) (a s) (bal s), ∀ p' ∈ balExt (E s) (a s) (bal s),
        p.2 = p'.2 → p = p') ∧
      (∀ s, ∀ p ∈ balExt (E s) (a s) (bal s), p.1 ≠ p.2) ∧
      (∀ s t, #((balExt (E s) (a s) (bal s)).filter (·.1 ∈ cl s t)) =
        #((balExt (E s) (a s) (bal s)).filter (·.2 ∈ cl s (finRotate k t)))) ∧
      (∀ s, ∃ rk : X → ℕ, ∀ p ∈ balExt (E s) (a s) (bal s), rk p.2 < rk p.1) ∧
      -- the heads `a s y` are not tails of `PS s`
      (∀ s, ∀ e ∈ E s, ∀ p ∈ balExt (E s) (a s) (bal s), p.1 ≠ a s e.2) ∧
      -- clusters met
      (∀ s, ∀ p ∈ balExt (E s) (a s) (bal s), ∀ t, (p.1 ∈ cl s t ∨ p.2 ∈ cl s t) →
        ∃ v, (v ∈ Tg s ∨ ∃ e ∈ E s, v = e.1 ∨ v = e.2) ∧
          (t = pos s v ∨ t = finRotate k (pos s v) ∨ finRotate k t = pos s v)) := by
  have hcl : ∀ s t v, v ∈ cl s t → t = pos s v := fun s t v hv => by
    by_contra h
    exact disjoint_left.1 (hdisj s h) hv (hpos s v)
  -- step 1: head arcs
  obtain ⟨a, ha1, ha2, ha3⟩ := exists_head_matchings E Tg Hs ℓ U₁ δ₁ hEℓ hdeg hU hnum
  set D : Fin Q → Finset (X × X) := fun s => headExt (E s) (a s) with hD
  have hDℓ : ∀ s, #(D s) ≤ 2 * ℓ := fun s => (card_headExt_le _ _).trans (by
    have := hEℓ s; omega)
  -- arcs of `D s` cross the sides
  have hDcross : ∀ s, ∀ d ∈ D s, (d.1 ∈ SA ↔ d.2 ∉ SA) := by
    intro s d hd
    rcases mem_headExt.1 hd with hd | ⟨e, he, rfl⟩
    · have := hEside s d hd; tauto
    · have h1 := (hEside s e he).2
      have h2 := hTg s (ha1 s e he).1
      simp only
      tauto
  set BT : Fin Q → X × X → Finset X := fun s d => cl s ((finRotate k).symm (pos s d.2)) with hBT
  set BH : Fin Q → X × X → Finset X := fun s d => cl s (finRotate k (pos s d.1)) with hBH
  have hsideBT : ∀ s, ∀ d ∈ D s, (side s ((finRotate k).symm (pos s d.2)) ↔
      ¬ side s (finRotate k (pos s d.1))) := by
    intro s d hd
    have k1 := halt s ((finRotate k).symm (pos s d.2))
    rw [Equiv.apply_symm_apply] at k1
    have k2 := halt s (pos s d.1)
    have k3 := hside s _ _ (hpos s d.1)
    have k4 := hside s _ _ (hpos s d.2)
    have k5 := hDcross s d hd
    tauto
  -- step 2: balancing arcs
  obtain ⟨bal, hb1, hb2, hb3⟩ := exists_balancing D BT BH Hb (2 * ℓ) u hDℓ
    (fun s d hd W hW U hU' => hcand s _ _ (hsideBT s d hd) W hW U hU') hu
  -- vertex facts
  have hbalD : ∀ s, ∀ d ∈ D s, ∀ d' ∈ D s, (bal s d).1 ≠ d'.1 ∧ (bal s d).1 ≠ d'.2 ∧
      (bal s d).2 ≠ d'.1 ∧ (bal s d).2 ≠ d'.2 := fun s d hd d' hd' => (hb1 s d hd).2.2.2 d' hd'
  have hbal_cl1 : ∀ s, ∀ d ∈ D s, (bal s d).1 ∈ cl s ((finRotate k).symm (pos s d.2)) :=
    fun s d hd => (hb1 s d hd).1
  have hbal_cl2 : ∀ s, ∀ d ∈ D s, (bal s d).2 ∈ cl s (finRotate k (pos s d.1)) :=
    fun s d hd => (hb1 s d hd).2.1
  have hbal_loop : ∀ s, ∀ d ∈ D s, (bal s d).1 ≠ (bal s d).2 := by
    intro s d hd e
    have k1 := hside s _ _ (hbal_cl1 s d hd)
    have k2 := hside s _ _ (hbal_cl2 s d hd)
    have k3 := hsideBT s d hd
    rw [e] at k1
    tauto
  have hbal_inj : ∀ s, ∀ d ∈ D s, ∀ d' ∈ D s, bal s d = bal s d' → d = d' := by
    intro s d hd d' hd' h
    by_contra hne
    exact (hb2 s d hd d' hd' hne).1 (by rw [h])
  -- tails and heads of `D s`
  have hDtail : ∀ s, ∀ d ∈ D s, ∀ d' ∈ D s, d.1 = d'.1 → d = d' := by
    intro s d hd d' hd' h
    rcases mem_headExt.1 hd with hd | ⟨e, he, rfl⟩ <;>
      rcases mem_headExt.1 hd' with hd' | ⟨e', he', rfl⟩
    · exact hEinj1 s d hd d' hd' h
    · exact ((hEside s e' he').2
        (by rw [← show d.1 = e'.2 from h]; exact (hEside s d hd).1)).elim
    · exact ((hEside s e he).2
        (by rw [show e.2 = d'.1 from h]; exact (hEside s d' hd').1)).elim
    · simp only at h; rw [h]
  have hDhead : ∀ s, ∀ d ∈ D s, ∀ d' ∈ D s, d.2 = d'.2 → d = d' := by
    intro s d hd d' hd' h
    rcases mem_headExt.1 hd with hd | ⟨e, he, rfl⟩ <;>
      rcases mem_headExt.1 hd' with hd' | ⟨e', he', rfl⟩
    · exact hEinj2 s d hd d' hd' h
    · exact absurd (h ▸ hTg s (ha1 s e' he').1) (hEside s d hd).2
    · exact absurd (h.symm ▸ hTg s (ha1 s e he).1) (hEside s d' hd').2
    · simp only at h
      by_cases hee : e.2 = e'.2
      · rw [hee]
      · exact absurd h (ha2 s e he e' he' hee)
  have hDloop : ∀ s, ∀ d ∈ D s, d.1 ≠ d.2 := by
    intro s d hd e
    have := hDcross s d hd
    rw [e] at this
    tauto
  have hmemPS : ∀ s p, p ∈ balExt (E s) (a s) (bal s) ↔ p ∈ D s ∨ ∃ d ∈ D s, p = bal s d :=
    fun s p => mem_balExt
  refine ⟨a, bal, ha1, ha3, fun s d hd => (hb1 s d hd).2.2.1, hb3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- distinct tails
    intro s p hp p' hp' h
    rcases (hmemPS s p).1 hp with hp | ⟨d, hd, rfl⟩ <;>
      rcases (hmemPS s p').1 hp' with hp' | ⟨d', hd', rfl⟩
    · exact hDtail s p hp p' hp' h
    · exact absurd h.symm (hbalD s d' hd' p hp).1
    · exact absurd h (hbalD s d hd p' hp').1
    · by_cases hdd : d = d'
      · rw [hdd]
      · exact absurd h (hb2 s d hd d' hd' hdd).1
  · -- distinct heads
    intro s p hp p' hp' h
    rcases (hmemPS s p).1 hp with hp | ⟨d, hd, rfl⟩ <;>
      rcases (hmemPS s p').1 hp' with hp' | ⟨d', hd', rfl⟩
    · exact hDhead s p hp p' hp' h
    · exact absurd h.symm (hbalD s d' hd' p hp).2.2.2
    · exact absurd h (hbalD s d hd p' hp').2.2.2
    · by_cases hdd : d = d'
      · rw [hdd]
      · exact absurd h (hb2 s d hd d' hd' hdd).2.2.2
  · -- no loops
    intro s p hp
    rcases (hmemPS s p).1 hp with hp | ⟨d, hd, rfl⟩
    · exact hDloop s p hp
    · exact hbal_loop s d hd
  · -- local balance
    intro s t
    refine balanced_union_bal (cl s) (D s) (bal s) (fun d hd d' hd' h => hbal_inj s d hd d' hd' h)
      ?_ ?_ ?_ t
    · refine disjoint_left.2 fun d hd hd' => ?_
      obtain ⟨d', hd'', e⟩ := mem_image.1 hd'
      exact (hbalD s d' hd'' d hd).1 (congrArg Prod.fst e)
    · intro d hd t'
      have hb := hbal_cl1 s d hd
      constructor
      · intro h
        have e2 : t' = (finRotate k).symm (pos s d.2) :=
          (hcl s _ _ h).trans (hcl s _ _ hb).symm
        rw [e2, Equiv.apply_symm_apply]
        exact hpos s d.2
      · intro h
        have e2 : t' = (finRotate k).symm (pos s d.2) := by
          rw [← hcl s _ _ h, Equiv.symm_apply_apply]
        rw [e2]
        exact hb
    · intro d hd t'
      constructor
      · intro h
        have e1 := (hcl s _ _ h).trans (hcl s _ _ (hbal_cl2 s d hd)).symm
        rw [(finRotate k).injective e1]
        exact hpos s d.1
      · intro h
        rw [hcl s _ _ h]
        exact hbal_cl2 s d hd
  · -- rank
    intro s
    let ET : Finset X := (E s).image Prod.fst
    let PT : Finset X := (balExt (E s) (a s) (bal s)).image Prod.fst
    refine ⟨fun v => if v ∈ ET then 2 else if v ∈ PT then 1 else 0, fun p hp => ?_⟩
    have hPT : p.1 ∈ PT := mem_image_of_mem _ hp
    have hET2 : p.2 ∉ ET := by
      intro h
      obtain ⟨e, he, he2⟩ := mem_image.1 h
      have heD : e ∈ D s := mem_headExt.2 (Or.inl he)
      rcases (hmemPS s p).1 hp with hpD | ⟨d, hd, rfl⟩
      · rcases mem_headExt.1 hpD with hpE | ⟨e', he', rfl⟩
        · exact (hEside s p hpE).2 (he2 ▸ (hEside s e he).1)
        · exact (ha1 s e' he').2.2 e he |>.1 he2.symm
      · exact (hbalD s d hd e heD).2.2.1 he2.symm
    have hPT2 : p.1 ∉ ET → p.2 ∉ PT := by
      intro h1 h2
      obtain ⟨p', hp', hp'2⟩ := mem_image.1 h2
      rcases (hmemPS s p).1 hp with hpD | ⟨d, hd, rfl⟩
      · rcases mem_headExt.1 hpD with hpE | ⟨e', he', rfl⟩
        · exact h1 (mem_image_of_mem _ hpE)
        · -- `p = (y, a y)`; `a y` is not a tail
          rcases (hmemPS s p').1 hp' with hpD' | ⟨d', hd', rfl⟩
          · rcases mem_headExt.1 hpD' with hpE' | ⟨e'', he'', rfl⟩
            · exact (ha1 s e' he').2.2 p' hpE' |>.1 hp'2.symm
            · exact (hEside s e'' he'').2
                (by rw [show e''.2 = a s e'.2 from hp'2]; exact hTg s (ha1 s e' he').1)
          · have hd2 : (e'.2, a s e'.2) ∈ D s := mem_headExt.2 (Or.inr ⟨e', he', rfl⟩)
            exact (hbalD s d' hd' _ hd2).2.1 hp'2
      · rcases (hmemPS s p').1 hp' with hpD' | ⟨d', hd', rfl⟩
        · exact (hbalD s d hd p' hpD').2.2.1 hp'2.symm
        · by_cases hdd : d = d'
          · subst hdd; exact hbal_loop s d hd hp'2
          · exact (hb2 s d' hd' d hd (Ne.symm hdd)).2.1 hp'2
    by_cases h1 : p.1 ∈ ET
    · simp only [h1, ite_true, hET2, ite_false]
      split_ifs <;> omega
    · simp only [h1, ite_false, hPT, ite_true, hET2, hPT2 h1]
      omega
  · -- `a s y` is not a tail
    intro s e he p hp h
    have hD2 : (e.2, a s e.2) ∈ D s := mem_headExt.2 (Or.inr ⟨e, he, rfl⟩)
    rcases (hmemPS s p).1 hp with hpD | ⟨d, hd, rfl⟩
    · rcases mem_headExt.1 hpD with hpE | ⟨e', he', rfl⟩
      · exact (ha1 s e he).2.2 p hpE |>.1 h.symm
      · exact (hEside s e' he').2
          (by rw [show e'.2 = a s e.2 from h]; exact hTg s (ha1 s e he).1)
    · exact (hbalD s d hd _ hD2).2.1 h
  · -- clusters met
    have hDv : ∀ s, ∀ d ∈ D s, ∀ v, (v = d.1 ∨ v = d.2) →
        (v ∈ Tg s ∨ ∃ e ∈ E s, v = e.1 ∨ v = e.2) := by
      intro s d hd v hv
      rcases mem_headExt.1 hd with hd | ⟨e, he, rfl⟩
      · exact Or.inr ⟨d, hd, hv⟩
      · rcases hv with rfl | rfl
        · exact Or.inr ⟨e, he, Or.inr rfl⟩
        · exact Or.inl (ha1 s e he).1
    intro s p hp t ht
    rcases (hmemPS s p).1 hp with hpD | ⟨d, hd, rfl⟩
    · rcases ht with ht | ht
      · exact ⟨p.1, hDv s p hpD _ (Or.inl rfl), Or.inl (hcl s _ _ ht)⟩
      · exact ⟨p.2, hDv s p hpD _ (Or.inr rfl), Or.inl (hcl s _ _ ht)⟩
    · rcases ht with ht | ht
      · refine ⟨d.2, hDv s d hd _ (Or.inr rfl), Or.inr (Or.inr ?_)⟩
        rw [(hcl s _ _ ht).trans (hcl s _ _ (hbal_cl1 s d hd)).symm, Equiv.apply_symm_apply]
      · exact ⟨d.1, hDv s d hd _ (Or.inl rfl), Or.inr (Or.inl
          ((hcl s _ _ ht).trans (hcl s _ _ (hbal_cl2 s d hd)).symm))⟩

end CKLOT
