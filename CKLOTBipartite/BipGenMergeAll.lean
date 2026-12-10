/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipGenMergeOne

/-!
# Merging all 1-factors of general path sequences (Lemma 5.4.6)

`exists_gen_merge_all`: the 1-factors `F s` are merged one after the other with
`exists_gen_merge_one`, each time using only the arcs of the reserve `H` not used by the factors
merged before at the same vertex. At most `P` factors merge through any cluster (`Ms s` are the
merging clusters of `F s`), so the reserve loses at most `P` arcs at every vertex.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

universe u

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem card_filter_le_of_subset {Y Z : Finset X} (hYZ : Y ⊆ Z) (P : X → Prop) [DecidablePred P] :
    #(Z.filter P) ≤ #(Y.filter P) + #(Z \ Y) := by
  refine (card_le_card fun y hy => ?_).trans (card_union_le _ _)
  rw [mem_filter] at hy
  by_cases h : y ∈ Y
  · exact mem_union_left _ (mem_filter.mpr ⟨h, hy.2⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hy.1, h⟩)

/-- **Merging all the 1-factors** (Lemma 5.4.6 for general path sequences). -/
theorem exists_gen_merge_all (n : ℕ) (p ε : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 10240) :
    ∃ N : ℕ, ∀ {X : Type u} [Fintype X] [DecidableEq X] (m q P e₀ : ℕ)
      (cl : Fin (n + 1) → Finset X) (F : Fin q → Equiv.Perm X) (Tails : Fin q → Finset X)
      (Ms : Fin q → Finset (Fin (n + 1))) (c₀ : Fin q → Fin (n + 1)) (H : X → X → Prop),
      N ≤ m → (16 : ℝ) * m ≤ (1 / 8 * p * m) ^ 2 → (∀ t, #(cl t) = m) →
      (Pairwise fun a b => Disjoint (cl a) (cl b)) → (∀ x, ∃ t, x ∈ cl t) →
      4 * e₀ ≤ m → (∀ s t, #((cl t).filter (· ∈ Tails s)) ≤ e₀) → (∀ s, c₀ s ∈ Ms s) →
      (∀ c, #(univ.filter fun s => c ∈ Ms s) ≤ P) →
      (∀ s x t, x ∉ Tails s → x ∈ cl t → F s x ∈ cl (finRotate (n + 1) t)) →
      (∀ s, ∀ x ∈ Tails s, ∀ t, x ∈ cl t → t ∈ Ms s) →
      (∀ s, ∀ x ∈ Tails s, ∀ t, F s x ∈ cl t → t ∈ Ms s) →
      (∀ s, ∃ rk : X → ℕ, ∀ x ∈ Tails s, rk (F s x) < rk x) →
      (∀ c, ∀ a ∈ cl c, 1 / 4 * p * m + P + e₀ ≤
        (#((cl (finRotate (n + 1) c)).filter (H a ·)) : ℝ)) →
      (∀ c, ∀ y ∈ cl (finRotate (n + 1) c), 1 / 4 * p * m + P + e₀ ≤
        (#((cl c).filter (H · y)) : ℝ)) →
      (∀ c, ∀ y ∈ cl (finRotate (n + 1) c), ∀ y' ∈ cl (finRotate (n + 1) c), y ≠ y' →
        (#((cl c).filter fun a => H a y ∧ H a y') : ℝ) ≤ 2 * p ^ 2 * m) →
      (∀ c, ∀ a ∈ cl c, ∀ a' ∈ cl c, a ≠ a' →
        (#((cl (finRotate (n + 1) c)).filter fun y => H a y ∧ H a' y) : ℝ) ≤ 2 * p ^ 2 * m) →
      (∀ c, ∀ A ⊆ cl c, ∀ B ⊆ cl (finRotate (n + 1) c), ε * m / 2 ≤ (#A : ℝ) →
        ε * m / 2 ≤ (#B : ℝ) →
        (1 - ε) * p * #A * #B + P * #B ≤ ((∑ y ∈ B, #(A.filter (H · y)) : ℕ) : ℝ)) →
      ∀ L : Fin q → List X, (∀ s, (L s).Nodup) →
        (∀ s, ∀ x ∈ L s, x ∈ subCl cl (Tails s) (c₀ s)) →
        (∀ s, ((L s).length : ℝ) ≤ (p ^ 3 * ε / 32768) ^ 3 * (m / 2)) →
      ∃ τ : Fin q → Equiv.Perm X, ∃ T' : Fin q → List X,
        (∀ s, (T' s).Nodup ∧ (∀ v, v ∈ T' s) ∧ CycChain (fun u w => τ s u = w) (T' s) ∧
          (L s).Sublist (T' s)) ∧
        (∀ s x y, (τ s).SameCycle x y) ∧
        (∀ s x, (∀ c ∈ Ms s, x ∉ subCl cl (Tails s) c) → τ s x = F s x) ∧
        (∀ s, ∀ c ∈ Ms s, ∀ x ∈ subCl cl (Tails s) c, H x (τ s x)) ∧
        (∀ s s' x, s ≠ s' → (∃ c ∈ Ms s, x ∈ subCl cl (Tails s) c) →
          (∃ c ∈ Ms s', x ∈ subCl cl (Tails s') c) → τ s x ≠ τ s' x) := by
  obtain ⟨N, hN⟩ := exists_gen_merge_one.{u} n p ε hp hp1 hε hε'
  refine ⟨N, ?_⟩
  intro X _ _ m q P e₀ cl F Tails Ms c₀ H hNm hdiag hcard hdisj hcov he₀m he₀ hc₀ hP hstep hTMs
    hHMs hrk hout hin hc1 hc2 hdens L hLnd hLS hLlen
  set nx := finRotate (n + 1) with hnx
  let inS : Fin q → X → Prop := fun s x => ∃ c ∈ Ms s, x ∈ subCl cl (Tails s) c
  have hScsub : ∀ s c, subCl cl (Tails s) c ⊆ cl c := fun s c => filter_subset _ _
  have hinS_c : ∀ s x c, x ∈ cl c → inS s x → c ∈ Ms s := by
    rintro s x c hx ⟨c', hc', hx'⟩
    rw [eq_of_mem_cl hdisj hx (hScsub s c' hx')]
    exact hc'
  have hPle : ∀ (T0 : Finset (Fin q)) c, #(T0.filter fun s' => c ∈ Ms s') ≤ P :=
    fun T0 c => (card_le_card (filter_subset_filter _ (subset_univ T0))).trans (hP c)
  have key : ∀ T0 : Finset (Fin q), ∃ τ : Fin q → Equiv.Perm X, ∃ T' : Fin q → List X,
      ∀ s ∈ T0,
      ((T' s).Nodup ∧ (∀ v, v ∈ T' s) ∧ CycChain (fun u w => τ s u = w) (T' s) ∧
        (L s).Sublist (T' s)) ∧
      (∀ x y, (τ s).SameCycle x y) ∧
      (∀ x, (∀ c ∈ Ms s, x ∉ subCl cl (Tails s) c) → τ s x = F s x) ∧
      (∀ c ∈ Ms s, ∀ x ∈ subCl cl (Tails s) c, H x (τ s x)) ∧
      (∀ s' ∈ T0, s ≠ s' → ∀ x, inS s x → inS s' x → τ s x ≠ τ s' x) := by
    intro T0
    induction T0 using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, fun _ => [], by simp⟩
    | insert s T0 hs ih =>
      obtain ⟨τ, T', hτ⟩ := ih
      obtain ⟨H'', hH''⟩ : ∃ H'' : X → X → Prop, ∀ a y,
          H'' a y ↔ H a y ∧ ∀ s' ∈ T0, inS s' a → τ s' a ≠ y :=
        ⟨_, fun _ _ => Iff.rfl⟩
      have hH''H : ∀ a y, H'' a y → H a y := fun a y h => ((hH'' a y).mp h).1
      have hbadO : ∀ c, ∀ a ∈ cl c, ∀ Y : Finset X,
          #(Y.filter (H a ·)) ≤ #(Y.filter (H'' a ·)) + P := by
        intro c a ha Y
        have h1 : Y.filter (H a ·) ⊆ Y.filter (H'' a ·) ∪
            (T0.filter fun s' => c ∈ Ms s').image fun s' => τ s' a := by
          intro y hy
          rw [mem_filter] at hy
          by_cases h : ∀ s' ∈ T0, inS s' a → τ s' a ≠ y
          · exact mem_union_left _ (mem_filter.mpr ⟨hy.1, (hH'' a y).mpr ⟨hy.2, h⟩⟩)
          · push Not at h
            obtain ⟨s', hs', hin', he⟩ := h
            exact mem_union_right _ (mem_image.mpr
              ⟨s', mem_filter.mpr ⟨hs', hinS_c s' a c ha hin'⟩, he⟩)
        exact (card_le_card h1).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left (card_image_le.trans (hPle T0 c)) _))
      have hbadI : ∀ c, ∀ Y ⊆ cl c, ∀ y,
          #(Y.filter (H · y)) ≤ #(Y.filter (H'' · y)) + P := by
        intro c Y hY y
        have h1 : Y.filter (H · y) ⊆ Y.filter (H'' · y) ∪
            (T0.filter fun s' => c ∈ Ms s').image fun s' => (τ s').symm y := by
          intro a ha
          rw [mem_filter] at ha
          by_cases h : ∀ s' ∈ T0, inS s' a → τ s' a ≠ y
          · exact mem_union_left _ (mem_filter.mpr ⟨ha.1, (hH'' a y).mpr ⟨ha.2, h⟩⟩)
          · push Not at h
            obtain ⟨s', hs', hin', he⟩ := h
            refine mem_union_right _ (mem_image.mpr
              ⟨s', mem_filter.mpr ⟨hs', hinS_c s' a c (hY ha.1) hin'⟩, ?_⟩)
            rw [← he, Equiv.symm_apply_apply]
        exact (card_le_card h1).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left (card_image_le.trans (hPle T0 c)) _))
      -- the conditions of `exists_gen_merge_one` for `F s`
      have hcond : ∀ c ∈ Ms s, MergeConds H'' (subCl cl (Tails s) c)
          ((subCl cl (Tails s) c).image (F s)) p ε m := by
        intro c _
        set S := subCl cl (Tails s) c with hSdef
        have hSsub : S ⊆ cl c := hScsub s c
        set T := S.image (F s) with hTdef
        have hTS : #T = #S := card_image_of_injective _ (F s).injective
        have hSm : #S + #((cl c).filter (· ∈ Tails s)) = m := by
          have h := card_filter_add_card_filter_not (s := cl c) (fun x => x ∈ Tails s)
          rw [hcard c] at h
          simp only [hSdef, subCl]
          omega
        have hSge : m ≤ e₀ + #S := by have := he₀ s c; omega
        have hTsub : T ⊆ cl (nx c) := fun y hy => by
          obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
          exact hstep s b c (mem_subCl.mp hb).2 (mem_subCl.mp hb).1
        have hTd : #(cl (nx c) \ T) ≤ e₀ := by
          rw [card_sdiff_of_subset hTsub, hcard, hTS]; omega
        have hSd : #(cl c \ S) ≤ e₀ := by
          rw [card_sdiff_of_subset hSsub, hcard]; omega
        have hSR : (m : ℝ) ≤ 2 * #S := by
          have : m ≤ 2 * #S := by omega
          exact_mod_cast this
        refine ⟨fun a ha => ?_, fun y hy => ?_, fun y hy y' hy' hne => ?_,
          fun a ha a' ha' hne => ?_, fun A hA B hB hAε hBε => ?_⟩
        · have k1 := card_filter_le_of_subset hTsub (H a ·)
          have k2 := hbadO c a (hSsub ha) T
          have k3 := hout c a (hSsub ha)
          have : (#((cl (nx c)).filter (H a ·)) : ℝ) ≤ #(T.filter (H'' a ·)) + P + e₀ := by
            exact_mod_cast (show #((cl (nx c)).filter (H a ·)) ≤
              #(T.filter (H'' a ·)) + P + e₀ by omega)
          linarith
        · have k1 := card_filter_le_of_subset hSsub (H · y)
          have k2 := hbadI c S hSsub y
          have k3 := hin c y (hTsub hy)
          have : (#((cl c).filter (H · y)) : ℝ) ≤ #(S.filter (H'' · y)) + P + e₀ := by
            exact_mod_cast (show #((cl c).filter (H · y)) ≤
              #(S.filter (H'' · y)) + P + e₀ by omega)
          linarith
        · refine le_trans ?_ (hc1 c y (hTsub hy) y' (hTsub hy') hne)
          exact_mod_cast card_le_card fun a ha => by
            rw [mem_filter] at ha ⊢
            exact ⟨hSsub ha.1, hH''H _ _ ha.2.1, hH''H _ _ ha.2.2⟩
        · refine le_trans ?_ (hc2 c a (hSsub ha) a' (hSsub ha') hne)
          exact_mod_cast card_le_card fun y hy => by
            rw [mem_filter] at hy ⊢
            exact ⟨hTsub hy.1, hH''H _ _ hy.2.1, hH''H _ _ hy.2.2⟩
        · have hεS : ε * m / 2 ≤ ε * #S := by
            have := mul_le_mul_of_nonneg_left hSR hε.le
            linarith
          have e1 := hdens c A (hA.trans hSsub) B (hB.trans hTsub) (hεS.trans hAε)
            (hεS.trans hBε)
          have e2 : (∑ y ∈ B, #(A.filter (H · y)) : ℕ) ≤
              (∑ y ∈ B, #(A.filter (H'' · y))) + #B * P := by
            calc (∑ y ∈ B, #(A.filter (H · y)) : ℕ)
                ≤ ∑ y ∈ B, (#(A.filter (H'' · y)) + P) :=
                  sum_le_sum fun y _ => hbadI c A (hA.trans hSsub) y
              _ = (∑ y ∈ B, #(A.filter (H'' · y))) + #B * P := by
                rw [sum_add_distrib, sum_const, smul_eq_mul]
          have e3 := Nat.cast_le (α := ℝ) |>.mpr e2
          rw [Nat.cast_add, Nat.cast_mul] at e3
          linarith
      obtain ⟨τ', h1, h2, h3, T'', hT1, hT2, hT3, hT4⟩ := hN m e₀ cl (F s) (Tails s) (Ms s) (c₀ s)
        H'' hNm hdiag hcard hdisj hcov he₀m (he₀ s) (hc₀ s) (hstep s) (hTMs s) (hHMs s) (hrk s)
        hcond (L s) (hLnd s) (hLS s) (hLlen s)
      refine ⟨Function.update τ s τ', Function.update T' s T'', fun s₁ hs₁ => ?_⟩
      rcases mem_insert.mp hs₁ with h | hs₁'
      · subst h
        simp only [Function.update_self]
        refine ⟨⟨hT1, hT2, hT3, hT4⟩, h1, h2, fun c hc x hx => hH''H _ _ (h3 c hc x hx),
          fun s' hs' hne x hx hx' => ?_⟩
        have hs'T : s' ∈ T0 := (mem_insert.mp hs').resolve_left (Ne.symm hne)
        rw [Function.update_of_ne (Ne.symm hne)]
        obtain ⟨c, hc, hxc⟩ := hx
        exact fun e => ((hH'' x _).mp (h3 c hc x hxc)).2 s' hs'T hx' e.symm
      · have hne : s₁ ≠ s := fun e => hs (e ▸ hs₁')
        obtain ⟨a1, a2, a3, a4, a5⟩ := hτ s₁ hs₁'
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
        refine ⟨a1, a2, a3, a4, fun s' hs' hne' x hx hx' => ?_⟩
        by_cases hs's : s' = s
        · rw [hs's, Function.update_self]
          rw [hs's] at hx'
          obtain ⟨c, hc, hxc⟩ := hx'
          exact fun e => ((hH'' x _).mp (h3 c hc x hxc)).2 s₁ hs₁' hx e
        · rw [Function.update_of_ne hs's]
          exact a5 s' ((mem_insert.mp hs').resolve_left hs's) hne' x hx hx'
  obtain ⟨τ, T', hτ⟩ := key univ
  exact ⟨τ, T', fun s => (hτ s (mem_univ s)).1, fun s => (hτ s (mem_univ s)).2.1,
    fun s => (hτ s (mem_univ s)).2.2.1, fun s => (hτ s (mem_univ s)).2.2.2.1,
    fun s s' x hne hx hx' => (hτ s (mem_univ s)).2.2.2.2 s' (mem_univ s') hne x hx hx'⟩

end CKLOT
