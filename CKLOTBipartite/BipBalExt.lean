/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CyclicFactors

/-!
# The greedy steps of Lemma 5.5.3 (balanced extensions in the bipartite case)

The proof of Lemma 5.5.3 extends `J*_dir` in two greedy steps, here in a form independent of the
cluster structure (the local balance is checked by the user of these lemmas):

* `exists_head_matchings` (first step, `(α_s)–(δ_s)`): every fictive arc `x → y` of `E s` is
  extended by an arc `y → a` of the reserve `Hs` with `a` in the target set `Tg s` (the cluster
  `A_{i₁}`), the `a` distinct and outside `V(E s)`; no reserve edge `ya` is used twice. Each head
  `y` is a fictive head for at most `U₁` indices (memoir's (ii)), so `U₁ + 3ℓ < δ₁` suffices.
* `exists_balancing` (second step, `(b1)–(b3)`): every arc `d` of `D s` receives a balancing arc
  `f` of the reserve `Hb` from `BT s d` to `BH s d`, vertex-disjoint from `D s` and from the other
  balancing arcs of `s`, and no reserve edge is used twice (as an undirected edge). The hypothesis
  is that `Hb` has an available arc avoiding any `4ℓ` vertices and any `u` used pairs.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **First greedy step of Lemma 5.5.3**: the arcs `y → a` from the heads of the fictive arcs. -/
theorem exists_head_matchings {Q : ℕ} (E : Fin Q → Finset (X × X)) (Tg : Fin Q → Finset X)
    (Hs : X → X → Prop) (ℓ U₁ δ₁ : ℕ) (hEℓ : ∀ s, #(E s) ≤ ℓ)
    (hdeg : ∀ s, ∀ e ∈ E s, δ₁ ≤ #((Tg s).filter (Hs e.2 ·)))
    (hU : ∀ y, #(univ.filter fun s => ∃ e ∈ E s, e.2 = y) ≤ U₁)
    (hnum : U₁ + 3 * ℓ < δ₁) :
    ∃ a : Fin Q → X → X,
      (∀ s, ∀ e ∈ E s, a s e.2 ∈ Tg s ∧ Hs e.2 (a s e.2) ∧
        ∀ e' ∈ E s, a s e.2 ≠ e'.1 ∧ a s e.2 ≠ e'.2) ∧
      (∀ s, ∀ e ∈ E s, ∀ e' ∈ E s, e.2 ≠ e'.2 → a s e.2 ≠ a s e'.2) ∧
      (∀ s s', s ≠ s' → ∀ e ∈ E s, ∀ e' ∈ E s', e.2 = e'.2 → a s e.2 ≠ a s' e'.2) := by
  have key : ∀ T0 : Finset (Fin Q), ∃ a : Fin Q → X → X,
      (∀ s ∈ T0, ∀ e ∈ E s, a s e.2 ∈ Tg s ∧ Hs e.2 (a s e.2) ∧
        ∀ e' ∈ E s, a s e.2 ≠ e'.1 ∧ a s e.2 ≠ e'.2) ∧
      (∀ s ∈ T0, ∀ e ∈ E s, ∀ e' ∈ E s, e.2 ≠ e'.2 → a s e.2 ≠ a s e'.2) ∧
      (∀ s ∈ T0, ∀ s' ∈ T0, s ≠ s' → ∀ e ∈ E s, ∀ e' ∈ E s', e.2 = e'.2 →
        a s e.2 ≠ a s' e'.2) := by
    intro T0
    induction T0 using Finset.induction_on with
    | empty => exact ⟨fun _ x => x, by simp, by simp, by simp⟩
    | insert s T0 hs ih =>
      obtain ⟨a, ha1, ha2, ha3⟩ := ih
      let Vs : Finset X := (E s).image Prod.fst ∪ (E s).image Prod.snd
      have hVs : #Vs ≤ 2 * ℓ := by
        show #((E s).image Prod.fst ∪ (E s).image Prod.snd) ≤ 2 * ℓ
        have := card_union_le ((E s).image Prod.fst) ((E s).image Prod.snd)
        have := (card_image_le : #((E s).image (Prod.fst)) ≤ #(E s))
        have := (card_image_le : #((E s).image (Prod.snd)) ≤ #(E s))
        have := hEℓ s
        omega
      let bad : X → Finset X := fun y =>
        (T0.filter fun s' => ∃ e' ∈ E s', e'.2 = y).image fun s' => a s' y
      have hbad : ∀ y, #(bad y) ≤ U₁ := fun y => card_image_le.trans
        ((card_le_card (filter_subset_filter _ (subset_univ T0))).trans (hU y))
      let cand : X → Finset X := fun y => ((Tg s).filter (Hs y ·)) \ (Vs ∪ bad y)
      -- the inner greedy over the arcs of `E s`
      have inner : ∀ I ⊆ E s, ∃ b : X → X, (∀ e ∈ I, b e.2 ∈ cand e.2) ∧
          ∀ e ∈ I, ∀ e' ∈ I, e.2 ≠ e'.2 → b e.2 ≠ b e'.2 := by
        intro I
        induction I using Finset.induction_on with
        | empty => exact fun _ => ⟨id, by simp, by simp⟩
        | insert e I he ihI =>
          intro hsub
          obtain ⟨b, hb1, hb2⟩ := ihI ((subset_insert _ _).trans hsub)
          have heE : e ∈ E s := hsub (mem_insert_self e I)
          by_cases hold : ∃ e' ∈ I, e'.2 = e.2
          · -- the head was treated already
            obtain ⟨e', he', hee⟩ := hold
            refine ⟨b, fun e₁ he₁ => ?_, fun e₁ he₁ e₂ he₂ hne => ?_⟩
            · rcases mem_insert.mp he₁ with rfl | he₁
              · rw [← hee]; exact hb1 e' he'
              · exact hb1 e₁ he₁
            · have k : ∀ e₃ ∈ insert e I, ∃ e₄ ∈ I, e₄.2 = e₃.2 := fun e₃ he₃ => by
                rcases mem_insert.mp he₃ with rfl | he₃
                · exact ⟨e', he', hee⟩
                · exact ⟨e₃, he₃, rfl⟩
              obtain ⟨e₃, he₃, h3⟩ := k e₁ he₁
              obtain ⟨e₄, he₄, h4⟩ := k e₂ he₂
              rw [← h3, ← h4] at hne ⊢
              exact hb2 e₃ he₃ e₄ he₄ hne
          · push Not at hold
            have hc : #(I.image fun e' => b e'.2) < #(cand e.2) := by
              have h1 : #(I.image fun e' => b e'.2) ≤ ℓ :=
                card_image_le.trans ((card_le_card ((subset_insert _ _).trans hsub)).trans
                  (hEℓ s))
              have h2 : #((Tg s).filter (Hs e.2 ·)) ≤ #(cand e.2) + #(Vs ∪ bad e.2) := by
                have := card_sdiff_add_card_inter ((Tg s).filter (Hs e.2 ·)) (Vs ∪ bad e.2)
                have := card_le_card (inter_subset_right (s₁ := (Tg s).filter (Hs e.2 ·))
                  (s₂ := Vs ∪ bad e.2))
                simp only [cand]
                omega
              have h3 := card_union_le Vs (bad e.2)
              have h4 := hbad e.2
              have h5 := hdeg s e heE
              omega
            obtain ⟨c, hc1, hc2⟩ := exists_mem_notMem_of_card_lt_card hc
            refine ⟨Function.update b e.2 c, fun e₁ he₁ => ?_, fun e₁ he₁ e₂ he₂ hne => ?_⟩
            · rcases mem_insert.mp he₁ with rfl | he₁
              · rw [Function.update_self]; exact hc1
              · rw [Function.update_of_ne (hold e₁ he₁)]; exact hb1 e₁ he₁
            · have upd : ∀ e₃ ∈ I, Function.update b e.2 c e₃.2 = b e₃.2 := fun e₃ he₃ =>
                Function.update_of_ne (hold e₃ he₃) _ _
              rcases mem_insert.mp he₁ with h₁ | hI₁ <;> rcases mem_insert.mp he₂ with h₂ | hI₂
              · exact absurd (by rw [h₁, h₂]) hne
              · subst h₁
                rw [Function.update_self, upd e₂ hI₂]
                exact fun h => hc2 (mem_image.mpr ⟨e₂, hI₂, h.symm⟩)
              · subst h₂
                rw [Function.update_self, upd e₁ hI₁]
                exact fun h => hc2 (mem_image.mpr ⟨e₁, hI₁, h⟩)
              · rw [upd e₁ hI₁, upd e₂ hI₂]; exact hb2 e₁ hI₁ e₂ hI₂ hne
      obtain ⟨b, hb1, hb2⟩ := inner (E s) subset_rfl
      have hcand : ∀ e ∈ E s, b e.2 ∈ Tg s ∧ Hs e.2 (b e.2) ∧ b e.2 ∉ Vs ∧ b e.2 ∉ bad e.2 := by
        intro e he
        have h := hb1 e he
        simp only [cand, mem_sdiff, mem_filter, mem_union, not_or] at h
        exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
      refine ⟨Function.update a s b, fun s₁ hs₁ e he => ?_, fun s₁ hs₁ e he e' he' hne => ?_,
        fun s₁ hs₁ s₂ hs₂ hne e he e' he' hee => ?_⟩
      · rcases mem_insert.mp hs₁ with rfl | hs₁
        · rw [Function.update_self]
          obtain ⟨k1, k2, k3, -⟩ := hcand e he
          refine ⟨k1, k2, fun e' he' => ⟨fun h => k3 ?_, fun h => k3 ?_⟩⟩
          · exact mem_union_left _ (mem_image.mpr ⟨e', he', h.symm⟩)
          · exact mem_union_right _ (mem_image.mpr ⟨e', he', h.symm⟩)
        · have : s₁ ≠ s := fun h => hs (h ▸ hs₁)
          rw [Function.update_of_ne this]; exact ha1 s₁ hs₁ e he
      · rcases mem_insert.mp hs₁ with rfl | hs₁
        · rw [Function.update_self]; exact hb2 e he e' he' hne
        · have : s₁ ≠ s := fun h => hs (h ▸ hs₁)
          rw [Function.update_of_ne this]; exact ha2 s₁ hs₁ e he e' he' hne
      · have hbadmem : ∀ s' ∈ T0, ∀ e₁ ∈ E s', ∀ e₂ ∈ E s, e₁.2 = e₂.2 → a s' e₁.2 ∈ bad e₂.2 :=
          fun s' hs' e₁ he₁ e₂ he₂ h => mem_image.mpr
            ⟨s', mem_filter.mpr ⟨hs', e₁, he₁, h⟩, by rw [h]⟩
        rcases mem_insert.mp hs₁ with h₁ | hI₁ <;> rcases mem_insert.mp hs₂ with h₂ | hI₂
        · exact absurd (h₁.trans h₂.symm) hne
        · subst h₁
          rw [Function.update_self, Function.update_of_ne (Ne.symm hne)]
          intro h
          exact (hcand e he).2.2.2 (h ▸ hbadmem s₂ hI₂ e' he' e he hee.symm)
        · subst h₂
          rw [Function.update_self, Function.update_of_ne hne]
          intro h
          exact (hcand e' he').2.2.2 (h.symm ▸ hbadmem s₁ hI₁ e he e' he' hee)
        · have h1 : s₁ ≠ s := fun h => hs (h ▸ hI₁)
          have h2 : s₂ ≠ s := fun h => hs (h ▸ hI₂)
          rw [Function.update_of_ne h1, Function.update_of_ne h2]
          exact ha3 s₁ hI₁ s₂ hI₂ hne e he e' he' hee
  obtain ⟨a, h1, h2, h3⟩ := key univ
  exact ⟨a, fun s => h1 s (mem_univ s), fun s => h2 s (mem_univ s),
    fun s s' hne => h3 s (mem_univ s) s' (mem_univ s') hne⟩

/-- **Second greedy step of Lemma 5.5.3**: balancing arcs for all arcs of `D s`. -/
theorem exists_balancing {Q : ℕ} (D : Fin Q → Finset (X × X)) (BT BH : Fin Q → X × X → Finset X)
    (Hb : X → X → Prop) (ℓ u : ℕ) (hDℓ : ∀ s, #(D s) ≤ ℓ)
    (hcand : ∀ s, ∀ d ∈ D s, ∀ W : Finset X, #W ≤ 4 * ℓ → ∀ U : Finset (X × X), #U ≤ u →
      ∃ f : X × X, f.1 ∈ BT s d ∧ f.2 ∈ BH s d ∧ Hb f.1 f.2 ∧ f.1 ∉ W ∧ f.2 ∉ W ∧ f ∉ U)
    (hu : 2 * Q * ℓ ≤ u) :
    ∃ bal : Fin Q → X × X → X × X,
      (∀ s, ∀ d ∈ D s, (bal s d).1 ∈ BT s d ∧ (bal s d).2 ∈ BH s d ∧
        Hb (bal s d).1 (bal s d).2 ∧
        ∀ d' ∈ D s, (bal s d).1 ≠ d'.1 ∧ (bal s d).1 ≠ d'.2 ∧ (bal s d).2 ≠ d'.1 ∧
          (bal s d).2 ≠ d'.2) ∧
      (∀ s, ∀ d ∈ D s, ∀ d' ∈ D s, d ≠ d' →
        (bal s d).1 ≠ (bal s d').1 ∧ (bal s d).1 ≠ (bal s d').2 ∧
        (bal s d).2 ≠ (bal s d').1 ∧ (bal s d).2 ≠ (bal s d').2) ∧
      (∀ s s', s ≠ s' → ∀ d ∈ D s, ∀ d' ∈ D s',
        bal s d ≠ bal s' d' ∧ bal s d ≠ (bal s' d').swap) := by
  have key : ∀ T0 : Finset (Fin Q), ∃ bal : Fin Q → X × X → X × X,
      (∀ s ∈ T0, ∀ d ∈ D s, (bal s d).1 ∈ BT s d ∧ (bal s d).2 ∈ BH s d ∧
        Hb (bal s d).1 (bal s d).2 ∧
        ∀ d' ∈ D s, (bal s d).1 ≠ d'.1 ∧ (bal s d).1 ≠ d'.2 ∧ (bal s d).2 ≠ d'.1 ∧
          (bal s d).2 ≠ d'.2) ∧
      (∀ s ∈ T0, ∀ d ∈ D s, ∀ d' ∈ D s, d ≠ d' →
        (bal s d).1 ≠ (bal s d').1 ∧ (bal s d).1 ≠ (bal s d').2 ∧
        (bal s d).2 ≠ (bal s d').1 ∧ (bal s d).2 ≠ (bal s d').2) ∧
      (∀ s ∈ T0, ∀ s' ∈ T0, s ≠ s' → ∀ d ∈ D s, ∀ d' ∈ D s',
        bal s d ≠ bal s' d' ∧ bal s d ≠ (bal s' d').swap) := by
    intro T0
    induction T0 using Finset.induction_on with
    | empty => exact ⟨fun _ d => d, by simp, by simp, by simp⟩
    | insert s T0 hs ih =>
      obtain ⟨bal, hb1, hb2, hb3⟩ := ih
      let Vs : Finset X := (D s).image Prod.fst ∪ (D s).image Prod.snd
      have hVs : #Vs ≤ 2 * ℓ := by
        show #((D s).image Prod.fst ∪ (D s).image Prod.snd) ≤ 2 * ℓ
        have := card_union_le ((D s).image Prod.fst) ((D s).image Prod.snd)
        have := (card_image_le : #((D s).image (Prod.fst)) ≤ #(D s))
        have := (card_image_le : #((D s).image (Prod.snd)) ≤ #(D s))
        have := hDℓ s
        omega
      let U : Finset (X × X) :=
        T0.biUnion fun s' => (D s').image (bal s') ∪ (D s').image fun d => (bal s' d).swap
      have hU : #U ≤ u := by
        have h1 : #U ≤ ∑ s' ∈ T0, #((D s').image (bal s') ∪
            (D s').image fun d => (bal s' d).swap) := card_biUnion_le
        have h2 : ∀ s' ∈ T0, #((D s').image (bal s') ∪ (D s').image fun d => (bal s' d).swap)
            ≤ 2 * ℓ := by
          intro s' _
          have := card_union_le ((D s').image (bal s')) ((D s').image fun d => (bal s' d).swap)
          have := (card_image_le : #((D s').image (bal s')) ≤ #(D s'))
          have := (card_image_le : #((D s').image (fun d => (bal s' d).swap)) ≤ #(D s'))
          have := hDℓ s'
          omega
        have h3 := sum_le_sum h2
        rw [sum_const, smul_eq_mul] at h3
        have h4 : #T0 ≤ Q := card_le_univ T0 |>.trans (by simp)
        have h5 : #T0 * (2 * ℓ) ≤ Q * (2 * ℓ) := Nat.mul_le_mul_right _ h4
        have : Q * (2 * ℓ) = 2 * Q * ℓ := by ring
        omega
      -- the inner greedy over the arcs of `D s`
      have inner : ∀ I ⊆ D s, ∃ g : X × X → X × X,
          (∀ d ∈ I, (g d).1 ∈ BT s d ∧ (g d).2 ∈ BH s d ∧ Hb (g d).1 (g d).2 ∧
            (g d).1 ∉ Vs ∧ (g d).2 ∉ Vs ∧ g d ∉ U) ∧
          (∀ d ∈ I, ∀ d' ∈ I, d ≠ d' → (g d).1 ≠ (g d').1 ∧ (g d).1 ≠ (g d').2 ∧
            (g d).2 ≠ (g d').1 ∧ (g d).2 ≠ (g d').2) := by
        intro I
        induction I using Finset.induction_on with
        | empty => exact fun _ => ⟨id, by simp, by simp⟩
        | insert d I hd ihI =>
          intro hsub
          obtain ⟨g, hg1, hg2⟩ := ihI ((subset_insert _ _).trans hsub)
          let W : Finset X := Vs ∪ (I.image fun d' => (g d').1) ∪ (I.image fun d' => (g d').2)
          have hW : #W ≤ 4 * ℓ := by
            have hI : #I ≤ ℓ := (card_le_card ((subset_insert _ _).trans hsub)).trans (hDℓ s)
            show #(Vs ∪ (I.image fun d' => (g d').1) ∪ (I.image fun d' => (g d').2)) ≤ 4 * ℓ
            have := card_union_le (Vs ∪ (I.image fun d' => (g d').1)) (I.image fun d' => (g d').2)
            have := card_union_le Vs (I.image fun d' => (g d').1)
            have := (card_image_le : #((I).image (fun d' => (g d').1)) ≤ #(I))
            have := (card_image_le : #((I).image (fun d' => (g d').2)) ≤ #(I))
            omega
          obtain ⟨f, hf1, hf2, hf3, hf4, hf5, hf6⟩ :=
            hcand s d (hsub (mem_insert_self d I)) W hW U hU
          simp only [W, mem_union, mem_image, not_or, not_exists, not_and] at hf4 hf5
          refine ⟨Function.update g d f, fun d₁ hd₁ => ?_, fun d₁ hd₁ d₂ hd₂ hne => ?_⟩
          · rcases mem_insert.mp hd₁ with rfl | hd₁
            · rw [Function.update_self]
              exact ⟨hf1, hf2, hf3, hf4.1.1, hf5.1.1, hf6⟩
            · have : d₁ ≠ d := fun h => hd (h ▸ hd₁)
              rw [Function.update_of_ne this]; exact hg1 d₁ hd₁
          · have upd : ∀ d₃ ∈ I, Function.update g d f d₃ = g d₃ := fun d₃ hd₃ =>
              Function.update_of_ne (fun h => hd (by rw [← h]; exact hd₃)) _ _
            rcases mem_insert.mp hd₁ with h₁ | hI₁ <;> rcases mem_insert.mp hd₂ with h₂ | hI₂
            · exact absurd (h₁.trans h₂.symm) hne
            · subst h₁
              rw [Function.update_self, upd d₂ hI₂]
              exact ⟨fun h => hf4.1.2 d₂ hI₂ h.symm, fun h => hf4.2 d₂ hI₂ h.symm,
                fun h => hf5.1.2 d₂ hI₂ h.symm, fun h => hf5.2 d₂ hI₂ h.symm⟩
            · subst h₂
              rw [Function.update_self, upd d₁ hI₁]
              exact ⟨fun h => hf4.1.2 d₁ hI₁ h, fun h => hf5.1.2 d₁ hI₁ h,
                fun h => hf4.2 d₁ hI₁ h, fun h => hf5.2 d₁ hI₁ h⟩
            · rw [upd d₁ hI₁, upd d₂ hI₂]; exact hg2 d₁ hI₁ d₂ hI₂ hne
      obtain ⟨g, hg1, hg2⟩ := inner (D s) subset_rfl
      have hUmem : ∀ s' ∈ T0, ∀ d' ∈ D s', bal s' d' ∈ U ∧ (bal s' d').swap ∈ U :=
        fun s' hs' d' hd' => ⟨mem_biUnion.mpr ⟨s', hs', mem_union_left _ (mem_image_of_mem _ hd')⟩,
          mem_biUnion.mpr ⟨s', hs', mem_union_right _ (mem_image.mpr ⟨d', hd', rfl⟩)⟩⟩
      refine ⟨Function.update bal s g, fun s₁ hs₁ d hd => ?_, fun s₁ hs₁ d hd d' hd' hne => ?_,
        fun s₁ hs₁ s₂ hs₂ hne d hd d' hd' => ?_⟩
      · rcases mem_insert.mp hs₁ with rfl | hs₁
        · rw [Function.update_self]
          obtain ⟨k1, k2, k3, k4, k5, -⟩ := hg1 d hd
          refine ⟨k1, k2, k3, fun d' hd' => ⟨fun h => k4 ?_, fun h => k4 ?_, fun h => k5 ?_,
            fun h => k5 ?_⟩⟩
          · exact mem_union_left _ (mem_image.mpr ⟨d', hd', h.symm⟩)
          · exact mem_union_right _ (mem_image.mpr ⟨d', hd', h.symm⟩)
          · exact mem_union_left _ (mem_image.mpr ⟨d', hd', h.symm⟩)
          · exact mem_union_right _ (mem_image.mpr ⟨d', hd', h.symm⟩)
        · have : s₁ ≠ s := fun h => hs (h ▸ hs₁)
          rw [Function.update_of_ne this]; exact hb1 s₁ hs₁ d hd
      · rcases mem_insert.mp hs₁ with rfl | hs₁
        · rw [Function.update_self]; exact hg2 d hd d' hd' hne
        · have : s₁ ≠ s := fun h => hs (h ▸ hs₁)
          rw [Function.update_of_ne this]; exact hb2 s₁ hs₁ d hd d' hd' hne
      · rcases mem_insert.mp hs₁ with h₁ | hI₁ <;> rcases mem_insert.mp hs₂ with h₂ | hI₂
        · exact absurd (h₁.trans h₂.symm) hne
        · subst h₁
          rw [Function.update_self, Function.update_of_ne (Ne.symm hne)]
          have k := (hg1 d hd).2.2.2.2.2
          obtain ⟨u1, u2⟩ := hUmem s₂ hI₂ d' hd'
          exact ⟨fun h => k (by rw [h]; exact u1), fun h => k (by rw [h]; exact u2)⟩
        · subst h₂
          rw [Function.update_self, Function.update_of_ne hne]
          have k := (hg1 d' hd').2.2.2.2.2
          obtain ⟨u1, u2⟩ := hUmem s₁ hI₁ d hd
          refine ⟨fun h => k (by rw [← h]; exact u1), fun h => k ?_⟩
          have : g d' = (bal s₁ d).swap := by rw [h, Prod.swap_swap]
          rw [this]; exact u2
        · have h1 : s₁ ≠ s := fun h => hs (h ▸ hI₁)
          have h2 : s₂ ≠ s := fun h => hs (h ▸ hI₂)
          rw [Function.update_of_ne h1, Function.update_of_ne h2]
          exact hb3 s₁ hI₁ s₂ hI₂ hne d hd d' hd'
  obtain ⟨bal, h1, h2, h3⟩ := key univ
  exact ⟨bal, fun s => h1 s (mem_univ s), fun s => h2 s (mem_univ s),
    fun s s' hne => h3 s (mem_univ s) s' (mem_univ s') hne⟩

end CKLOT
