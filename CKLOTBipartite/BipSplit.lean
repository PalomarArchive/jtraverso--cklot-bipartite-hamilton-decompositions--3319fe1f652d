/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipLemma436
public import CKLOTTwoCliques.TwoCliques.WeightedSampling

/-!
# Balanced splits of path systems (for Corollary 4.3.7 (c))

`exists_weighted_equipartition`: a set `W` with `|W| = |C| m` has a partition into blocks
`W_c` (`c ∈ C`) of size `m` such that, for every weight function `w_x` of a family,
`|Σ_{W_c} w_x − (m/|W|) Σ_W w_x| < λ`, provided `|C| Σ_x (m/|W|) Σ_u w_x(u)²/λ² < 1`
(random permutation of a fixed equipartition, `exists_permutation_avoiding` of
PALOMAR-2026-11-22-000032, Chebyshev `probability_weighted_dev_le`). This replaces the memoir's
Chernoff–Hoeffding estimate for the hypergeometric distribution in the proof of Corollary 4.3.7.

`exists_slice_assignment`: the `t = |C| t_K` path systems of one slice, `|C| t*_K` of them large,
are assigned to the blocks `c ∈ C` through injective maps `φ_c : Fin t*_K ⊕ Fin (t_K − t*_K) → Fin t`
(`inl` = large, `inr` = small), with `Σ_z w_x(φ_c z) ≥ (1/|C|) Σ_s w_x(s) − 2λ`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.UniformSubsetSampling

set_option linter.unusedSectionVars false

/-- **Weighted random equipartition.** -/
theorem exists_weighted_equipartition {W C : Type*} [Fintype W] [DecidableEq W] [Fintype C]
    [DecidableEq C] {m : ℕ} (hW : Fintype.card W = Fintype.card C * m) {ι : Type*} [Fintype ι]
    (w : ι → W → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hb : (Fintype.card C : ℝ) *
      ∑ x, (m : ℝ) / Fintype.card W * (∑ u, w x u ^ 2) / lam ^ 2 < 1) :
    ∃ blk : W → C, (∀ j, #(univ.filter fun u => blk u = j) = m) ∧
      ∀ x j, |∑ u ∈ univ.filter (fun u => blk u = j), w x u -
        (m : ℝ) / Fintype.card W * ∑ u, w x u| < lam := by
  classical
  by_cases h2 : 2 ≤ Fintype.card W
  · have hcW : Fintype.card W = Fintype.card (C × Fin m) := by
      rw [hW, Fintype.card_prod, Fintype.card_fin]
    let e := Fintype.equivOfCardEq hcW
    let blocks : C → Finset W := fun i => univ.filter fun x => (e x).1 = i
    have hblk : ∀ i, #(blocks i) = m := by
      intro i
      let ei : Fin m ↪ W := ⟨fun j => e.symm (i, j), fun j k h => by
        have h' := e.symm.injective h
        rw [Prod.mk.injEq] at h'
        exact h'.2⟩
      have : blocks i = (univ : Finset (Fin m)).map ei := by
        ext x
        simp only [blocks, mem_filter, mem_univ, true_and, mem_map]
        constructor
        · intro hx
          refine ⟨(e x).2, ?_⟩
          show e.symm (i, (e x).2) = x
          rw [← hx]
          exact e.symm_apply_apply x
        · rintro ⟨j, rfl⟩
          show (e (e.symm (i, j))).1 = i
          rw [Equiv.apply_symm_apply]
      rw [this, card_map, card_univ, Fintype.card_fin]
    have hmW : m ≤ Fintype.card W := by
      rw [hW]
      rcases Nat.eq_zero_or_pos (Fintype.card C) with h | h
      · rw [h, zero_mul] at hW; omega
      · exact Nat.le_mul_of_pos_left m h
    let bad : C → Finset W → Prop := fun _ X => ∃ x, lam ≤
      |∑ u ∈ X, w x u - (m : ℝ) / Fintype.card W * ∑ u, w x u|
    have hprob : ∀ i, probability #(blocks i) (bad i) ≤
        ∑ x, (m : ℝ) / Fintype.card W * (∑ u, w x u ^ 2) / lam ^ 2 := by
      intro i
      rw [hblk]
      refine (probability_exists_le m _).trans (sum_le_sum fun x _ => ?_)
      exact probability_weighted_dev_le m h2 hmW (w x) hlam
    have hsum : ∑ i, probability #(blocks i) (bad i) < 1 := by
      calc ∑ i, probability #(blocks i) (bad i) ≤
            ∑ _i : C, ∑ x, (m : ℝ) / Fintype.card W * (∑ u, w x u ^ 2) / lam ^ 2 :=
            sum_le_sum fun i _ => hprob i
        _ = (Fintype.card C : ℝ) *
            ∑ x, (m : ℝ) / Fintype.card W * (∑ u, w x u ^ 2) / lam ^ 2 := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ < 1 := hb
    obtain ⟨π, hπ⟩ := exists_permutation_avoiding blocks bad hsum
    have hfil : ∀ j, univ.filter (fun u => (e (π.symm u)).1 = j) = (blocks j).map π.toEmbedding := by
      intro j
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding, blocks]
      constructor
      · intro hu
        exact ⟨π.symm u, hu, π.apply_symm_apply u⟩
      · rintro ⟨v, hv, rfl⟩
        rw [π.symm_apply_apply]
        exact hv
    refine ⟨fun u => (e (π.symm u)).1, fun j => ?_, fun x j => ?_⟩
    · rw [hfil, card_map, hblk]
    · rw [hfil]
      have := hπ j
      simp only [bad, not_exists, not_le] at this
      exact this x
  · push Not at h2
    rcases Nat.lt_or_ge (Fintype.card W) 1 with h0 | h1
    · have hW0 : Fintype.card W = 0 := by omega
      haveI : IsEmpty W := Fintype.card_eq_zero_iff.mp hW0
      refine ⟨fun u => isEmptyElim u, fun j => ?_, fun x j => ?_⟩
      · have hC : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨j⟩
        have hm : m = 0 := by
          rw [hW0] at hW
          rcases Nat.mul_eq_zero.mp hW.symm with h | h
          · omega
          · exact h
        rw [hm, card_eq_zero]
        exact eq_empty_of_isEmpty _
      · simp only [univ_eq_empty, filter_empty, sum_empty, mul_zero, sub_zero, abs_zero]
        exact hlam
    · have hW1 : Fintype.card W = 1 := by omega
      have hcm : Fintype.card C = 1 ∧ m = 1 := by
        rw [hW1] at hW
        exact Nat.eq_one_of_mul_eq_one_right hW.symm |> fun h =>
          ⟨h, by rw [h, one_mul] at hW; exact hW.symm⟩
      obtain ⟨j0⟩ : Nonempty C := Fintype.card_pos_iff.mp (by omega)
      have hsub : ∀ j : C, j = j0 := fun j =>
        Fintype.card_le_one_iff.mp (le_of_eq hcm.1) j j0
      refine ⟨fun _ => j0, fun j => ?_, fun x j => ?_⟩
      · rw [hsub j, filter_true_of_mem fun _ _ => rfl, card_univ, hW1, hcm.2]
      · rw [hsub j, filter_true_of_mem fun _ _ => rfl, hW1, hcm.2]
        simp only [Nat.cast_one, div_one, one_mul, sub_self, abs_zero]
        exact hlam

/-- `(m/|W|) Σ_W w = (1/|C|) Σ_W w` when `|W| = |C| m`. -/
theorem mean_eq_of_card {W : Type*} [Fintype W] {c m : ℕ} (hc : 0 < c)
    (hW : Fintype.card W = c * m) (f : W → ℝ) :
    (m : ℝ) / Fintype.card W * ∑ u, f u = (1 / c) * ∑ u, f u := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have : Fintype.card W = 0 := by rw [hW, hm, mul_zero]
    haveI : IsEmpty W := Fintype.card_eq_zero_iff.mp this
    simp
  · rw [hW]
    push_cast
    have : (m : ℝ) / ((c : ℝ) * m) = 1 / c := by
      field_simp
    rw [this]

/-- The union bound of `exists_weighted_equipartition` for weights in `[0, 2]`. -/
theorem equip_bound {W C ι : Type*} [Fintype W] [Fintype C] [Fintype ι] {m t : ℕ}
    (hW : Fintype.card W = Fintype.card C * m) (hWt : Fintype.card W ≤ t) (w : ι → W → ℝ)
    (hw : ∀ x u, 0 ≤ w x u ∧ w x u ≤ 2) {lam : ℝ} (hlam : 0 < lam)
    (hb : 4 * (Fintype.card ι : ℝ) * t < lam ^ 2) :
    (Fintype.card C : ℝ) * ∑ x, (m : ℝ) / Fintype.card W * (∑ u, w x u ^ 2) / lam ^ 2 < 1 := by
  have hl2 : 0 < lam ^ 2 := by positivity
  have hterm : ∀ x, (m : ℝ) / Fintype.card W * (∑ u, w x u ^ 2) ≤ 4 * m := by
    intro x
    have hS : ∑ u, w x u ^ 2 ≤ 4 * Fintype.card W := by
      calc ∑ u, w x u ^ 2 ≤ ∑ _u : W, (4 : ℝ) := sum_le_sum fun u _ => by
            have := hw x u; nlinarith
        _ = 4 * Fintype.card W := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
    rcases Nat.eq_zero_or_pos (Fintype.card W) with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero, zero_mul]; positivity
    · have hN : (0 : ℝ) < Fintype.card W := by exact_mod_cast hpos
      calc (m : ℝ) / Fintype.card W * (∑ u, w x u ^ 2) ≤
            (m : ℝ) / Fintype.card W * (4 * Fintype.card W) :=
            mul_le_mul_of_nonneg_left hS (by positivity)
        _ = 4 * m := by field_simp
  have hsum : ∑ x, (m : ℝ) / Fintype.card W * (∑ u, w x u ^ 2) / lam ^ 2 ≤
      Fintype.card ι * (4 * m) / lam ^ 2 := by
    calc ∑ x, (m : ℝ) / Fintype.card W * (∑ u, w x u ^ 2) / lam ^ 2 ≤
          ∑ _x : ι, 4 * (m : ℝ) / lam ^ 2 :=
          sum_le_sum fun x _ => div_le_div_of_nonneg_right (hterm x) hl2.le
      _ = Fintype.card ι * (4 * m) / lam ^ 2 := by
          rw [sum_const, card_univ, nsmul_eq_mul]; ring
  have hCm : (Fintype.card C : ℝ) * m ≤ t := by
    have : ((Fintype.card C * m : ℕ) : ℝ) ≤ t := by rw [← hW]; exact_mod_cast hWt
    push_cast at this; exact this
  calc (Fintype.card C : ℝ) * ∑ x, (m : ℝ) / Fintype.card W * (∑ u, w x u ^ 2) / lam ^ 2 ≤
        (Fintype.card C : ℝ) * (Fintype.card ι * (4 * m) / lam ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ = 4 * Fintype.card ι * ((Fintype.card C : ℝ) * m) / lam ^ 2 := by ring
    _ ≤ 4 * Fintype.card ι * t / lam ^ 2 := by
        apply div_le_div_of_nonneg_right _ hl2.le
        exact mul_le_mul_of_nonneg_left hCm (by positivity)
    _ < 1 := by rw [div_lt_one hl2]; exact hb

/-- **Assignment of the path systems of one slice to the blocks.** -/
theorem exists_slice_assignment {C : Type*} [Fintype C] [DecidableEq C] {t tK tsK : ℕ}
    (hC : 0 < Fintype.card C) (big : Fin t → Prop) [DecidablePred big]
    (hbig : #(univ.filter big) = Fintype.card C * tsK) (ht : t = Fintype.card C * tK)
    {ι : Type*} [Fintype ι] (w : ι → Fin t → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hw : ∀ x s, 0 ≤ w x s ∧ w x s ≤ 2) (hb : 4 * (Fintype.card ι : ℝ) * t < lam ^ 2) :
    ∃ φ : C → Fin tsK ⊕ Fin (tK - tsK) → Fin t,
      (∀ c z c' z', φ c z = φ c' z' → c = c' ∧ z = z') ∧
      (∀ c z, big (φ c z) ↔ z.isLeft) ∧
      (∀ s, ∃ c z, φ c z = s) ∧
      ∀ x c, (1 / (Fintype.card C : ℝ)) * ∑ s, w x s - 2 * lam ≤ ∑ z, w x (φ c z) := by
  classical
  have hL : Fintype.card {s // big s} = Fintype.card C * tsK := by
    rw [Fintype.card_subtype]; exact hbig
  have hS : Fintype.card {s // ¬ big s} = Fintype.card C * (tK - tsK) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hL, ht, Nat.mul_sub]
  have hLt : Fintype.card {s // big s} ≤ t := by
    rw [Fintype.card_subtype]
    exact (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])
  have hSt : Fintype.card {s // ¬ big s} ≤ t := by
    rw [Fintype.card_subtype]
    exact (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])
  let wL : ι → {s // big s} → ℝ := fun x u => w x u.1
  let wS : ι → {s // ¬ big s} → ℝ := fun x u => w x u.1
  obtain ⟨blkL, hLc, hLd⟩ := exists_weighted_equipartition hL wL hlam
    (equip_bound hL hLt wL (fun x u => hw x u.1) hlam hb)
  obtain ⟨blkS, hSc, hSd⟩ := exists_weighted_equipartition hS wS hlam
    (equip_bound hS hSt wS (fun x u => hw x u.1) hlam hb)
  set LB : C → Finset {s // big s} := fun c => univ.filter fun u => blkL u = c with hLB
  set SB : C → Finset {s // ¬ big s} := fun c => univ.filter fun u => blkS u = c with hSB
  let eL : ∀ c, Fin tsK ≃ {u // u ∈ LB c} := fun c =>
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hLc c)).symm
  let eS : ∀ c, Fin (tK - tsK) ≃ {u // u ∈ SB c} := fun c =>
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hSc c)).symm
  let φ : C → Fin tsK ⊕ Fin (tK - tsK) → Fin t := fun c z =>
    Sum.elim (fun a => ((eL c a).1).1) (fun b => ((eS c b).1).1) z
  have hmemL : ∀ c (v : {u // u ∈ LB c}), blkL v.1 = c := fun c v => (mem_filter.1 v.2).2
  have hmemS : ∀ c (v : {u // u ∈ SB c}), blkS v.1 = c := fun c v => (mem_filter.1 v.2).2
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro c z c' z' h
    rcases z with a | b <;> rcases z' with a' | b'
    · simp only [φ, Sum.elim_inl] at h
      have h1 : (eL c a).1 = (eL c' a').1 := Subtype.ext h
      have hc : c = c' := by rw [← hmemL c (eL c a), ← hmemL c' (eL c' a'), h1]
      subst hc
      exact ⟨rfl, congrArg Sum.inl ((eL c).injective (Subtype.ext h1))⟩
    · exfalso
      simp only [φ, Sum.elim_inl, Sum.elim_inr] at h
      exact ((eS c' b').1).2 (h ▸ ((eL c a).1).2)
    · exfalso
      simp only [φ, Sum.elim_inl, Sum.elim_inr] at h
      exact ((eS c b).1).2 (h ▸ ((eL c' a').1).2)
    · simp only [φ, Sum.elim_inr] at h
      have h1 : (eS c b).1 = (eS c' b').1 := Subtype.ext h
      have hc : c = c' := by rw [← hmemS c (eS c b), ← hmemS c' (eS c' b'), h1]
      subst hc
      exact ⟨rfl, congrArg Sum.inr ((eS c).injective (Subtype.ext h1))⟩
  · intro c z
    rcases z with a | b
    · simp only [φ, Sum.elim_inl, Sum.isLeft_inl, iff_true]; exact ((eL c a).1).2
    · simp only [φ, Sum.elim_inr, Sum.isLeft_inr]
      exact ⟨fun h => absurd h ((eS c b).1).2, fun h => absurd h Bool.false_ne_true⟩
  · intro s
    by_cases hs : big s
    · let u : {s // big s} := ⟨s, hs⟩
      refine ⟨blkL u, Sum.inl ((eL (blkL u)).symm ⟨u, mem_filter.2 ⟨mem_univ _, rfl⟩⟩), ?_⟩
      simp only [φ, Sum.elim_inl, Equiv.apply_symm_apply, u]
    · let u : {s // ¬ big s} := ⟨s, hs⟩
      refine ⟨blkS u, Sum.inr ((eS (blkS u)).symm ⟨u, mem_filter.2 ⟨mem_univ _, rfl⟩⟩), ?_⟩
      simp only [φ, Sum.elim_inr, Equiv.apply_symm_apply, u]
  · intro x c
    have e1 : ∑ z, w x (φ c z) = ∑ u ∈ LB c, wL x u + ∑ u ∈ SB c, wS x u := by
      rw [Fintype.sum_sum_type]
      congr 1
      · rw [← sum_coe_sort (LB c)]
        exact Fintype.sum_equiv (eL c) _ _ fun a => rfl
      · rw [← sum_coe_sort (SB c)]
        exact Fintype.sum_equiv (eS c) _ _ fun b => rfl
    have e2 : ∑ s, w x s = ∑ u, wL x u + ∑ u, wS x u :=
      (Fintype.sum_subtype_add_sum_subtype big (w x)).symm
    have d1 := hLd x c
    have d2 := hSd x c
    rw [mean_eq_of_card hC hL] at d1
    rw [mean_eq_of_card hC hS] at d2
    rw [abs_lt] at d1 d2
    rw [e1, e2, mul_add]
    linarith [d1.1, d2.1]

end CKLOT
