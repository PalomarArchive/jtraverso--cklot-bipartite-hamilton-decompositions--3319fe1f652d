/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipGenMerge

/-!
# Merging a 1-factor extending a general path sequence (Lemmas 5.4.4–5.4.6 for one sequence)

`exists_gen_merge_one`: `σ` is a 1-factor winding around the cycle of clusters `V_t → V_{t+1}`
except at the tails of a general path sequence (`Tails`). `Ms` is a set of clusters containing every
cluster with a tail or a head of the path sequence, and `c₀ ∈ Ms`. Merging sets are
`S_c = V_c ∖ Tails` (`subCl`), `c ∈ Ms`.

1. (Lemma 5.4.4, as in the memoir with `J = {V_cV_{c+1} : c ∈ Ms}`) for `c ∈ Ms` in turn, the arcs
   leaving `S_c` are replaced by arcs of the reserve (`exists_partial_merge`); orbits only coarsen
   and `S_c` lies in a single orbit. The result is a single cycle: following the cycle of clusters
   from `c₀`, the orbit of `S_{c₀}` keeps at least `m − e₀` vertices of every cluster (`4e₀ ≤ m`),
   so it meets every `S_c`; and every orbit of `σ` meets some `S_c` (orbits through a tail reach
   the head of a path, which is no tail; the others wind around and meet `S_{c₀}`).
2. (Lemma 5.4.5) the arcs leaving `S_{c₀}` are replaced once more so that the Hamilton cycle
   visits a prescribed list `L ⊆ S_{c₀}` in order (`exists_ordered_sub_merge`).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

universe u

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The merging set `V_c ∖ Tails`. -/
def subCl {k : ℕ} (cl : Fin k → Finset X) (Tails : Finset X) (c : Fin k) : Finset X :=
  (cl c).filter (· ∉ Tails)

omit [Fintype X] in
theorem mem_subCl {k : ℕ} {cl : Fin k → Finset X} {Tails : Finset X} {c : Fin k} {x : X} :
    x ∈ subCl cl Tails c ↔ x ∈ cl c ∧ x ∉ Tails := mem_filter

/-- The reserve conditions for merging through `S` into `T` (minimum degree `pm/4`, codegrees at
most `2p²m`, relative density `(1 − ε)p` on `ε|S|`-sets). -/
structure MergeConds (H'' : X → X → Prop) (S T : Finset X) (p ε : ℝ) (m : ℕ) : Prop where
  out : ∀ a ∈ S, 1 / 4 * p * m ≤ (#(T.filter (H'' a ·)) : ℝ)
  inn : ∀ y ∈ T, 1 / 4 * p * m ≤ (#(S.filter (H'' · y)) : ℝ)
  cod1 : ∀ y ∈ T, ∀ y' ∈ T, y ≠ y' →
    (#(S.filter fun a => H'' a y ∧ H'' a y') : ℝ) ≤ 2 * p ^ 2 * m
  cod2 : ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' →
    (#(T.filter fun y => H'' a y ∧ H'' a' y) : ℝ) ≤ 2 * p ^ 2 * m
  dens : ∀ A ⊆ S, ∀ B ⊆ T, ε * #S ≤ (#A : ℝ) → ε * #S ≤ (#B : ℝ) →
    (1 - ε) * p * #A * #B ≤ ((∑ y ∈ B, #(A.filter (H'' · y)) : ℕ) : ℝ)

omit [Fintype X] in
/-- The conditions of `MergeConds` read through a permutation mapping `S` into `T`. -/
theorem MergeConds.of_image {H'' : X → X → Prop} {S T : Finset X} {p ε : ℝ} {m : ℕ}
    (hC : MergeConds H'' S T p ε m) (π : Equiv.Perm X) (hmap : ∀ b ∈ S, π b ∈ T)
    (hTS : #T = #S) :
    (∀ a ∈ S, 1 / 4 * p * m ≤ (#((S.image π).filter (H'' a ·)) : ℝ)) ∧
      (∀ b ∈ S, 1 / 4 * p * m ≤ (#(S.filter (H'' · (π b))) : ℝ)) ∧
      (∀ b ∈ S, ∀ b' ∈ S, b ≠ b' →
        (#(S.filter fun a => H'' a (π b) ∧ H'' a (π b')) : ℝ) ≤ 2 * p ^ 2 * m) ∧
      (∀ a ∈ S, ∀ a' ∈ S, a ≠ a' →
        (#((S.image π).filter fun y => H'' a y ∧ H'' a' y) : ℝ) ≤ 2 * p ^ 2 * m) ∧
      (∀ A ⊆ S, ∀ B ⊆ S, ε * #S ≤ (#A : ℝ) → ε * #S ≤ (#B : ℝ) →
        (1 - ε) * p * #A * #B ≤ ((∑ b ∈ B, #(A.filter (H'' · (π b))) : ℕ) : ℝ)) := by
  have hci : ∀ B : Finset X, #(B.image π) = #B := fun B => card_image_of_injective B π.injective
  have himg : S.image π = T := eq_of_subset_of_card_le
    (fun y hy => by obtain ⟨b, hb, rfl⟩ := mem_image.mp hy; exact hmap b hb)
    (by rw [hci, hTS])
  refine ⟨fun a ha => by rw [himg]; exact hC.out a ha, fun b hb => hC.inn _ (hmap b hb),
    fun b hb b' hb' hne => hC.cod1 _ (hmap b hb) _ (hmap b' hb') (fun h => hne (π.injective h)),
    fun a ha a' ha' hne => by rw [himg]; exact hC.cod2 a ha a' ha' hne,
    fun A hA B hB hAε hBε => ?_⟩
  have hB' : B.image π ⊆ T := fun y hy => by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy; exact hmap b (hB hb)
  have h := hC.dens A hA (B.image π) hB' hAε (by rw [hci]; exact hBε)
  rw [hci, sum_image (fun x _ y _ h => π.injective h)] at h
  exact h

/-- **Merging the 1-factor of a general path sequence into a Hamilton cycle visiting a prescribed
list in order** (Lemmas 5.4.4–5.4.6 for one path sequence). -/
theorem exists_gen_merge_one (n : ℕ) (p ε : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 10240) :
    ∃ N : ℕ, ∀ {X : Type u} [Fintype X] [DecidableEq X] (m e₀ : ℕ) (cl : Fin (n + 1) → Finset X)
      (σ : Equiv.Perm X) (Tails : Finset X) (Ms : Finset (Fin (n + 1))) (c₀ : Fin (n + 1))
      (H'' : X → X → Prop),
      N ≤ m → (16 : ℝ) * m ≤ (1 / 8 * p * m) ^ 2 → (∀ t, #(cl t) = m) →
      (Pairwise fun a b => Disjoint (cl a) (cl b)) → (∀ x, ∃ t, x ∈ cl t) →
      4 * e₀ ≤ m → (∀ t, #((cl t).filter (· ∈ Tails)) ≤ e₀) → c₀ ∈ Ms →
      (∀ x t, x ∉ Tails → x ∈ cl t → σ x ∈ cl (finRotate (n + 1) t)) →
      (∀ x ∈ Tails, ∀ t, x ∈ cl t → t ∈ Ms) →
      (∀ x ∈ Tails, ∀ t, σ x ∈ cl t → t ∈ Ms) →
      (∃ rk : X → ℕ, ∀ x ∈ Tails, rk (σ x) < rk x) →
      (∀ c ∈ Ms, MergeConds H'' (subCl cl Tails c) ((subCl cl Tails c).image σ) p ε m) →
      ∀ L : List X, L.Nodup → (∀ x ∈ L, x ∈ subCl cl Tails c₀) →
        (L.length : ℝ) ≤ (p ^ 3 * ε / 32768) ^ 3 * (m / 2) →
      ∃ τ : Equiv.Perm X, (∀ x y, τ.SameCycle x y) ∧
        (∀ x, (∀ c ∈ Ms, x ∉ subCl cl Tails c) → τ x = σ x) ∧
        (∀ c ∈ Ms, ∀ x ∈ subCl cl Tails c, H'' x (τ x)) ∧
        ∃ T' : List X, T'.Nodup ∧ (∀ v, v ∈ T') ∧ CycChain (fun u w => τ u = w) T' ∧
          L.Sublist T' := by
  obtain ⟨N₁, hN₁⟩ := exists_partial_merge.{u} p ε hp hp1 hε hε'
  obtain ⟨N₂, hN₂⟩ := exists_ordered_sub_merge.{u} p ε hp hp1 hε hε'
  refine ⟨max N₁ N₂ + 1, ?_⟩
  intro X _ _ m e₀ cl σ Tails Ms c₀ H'' hNm hdiag hcard hdisj hcov he₀m he₀ hc₀ hstep hTMs hHMs
    hrk hcond L hLnd hLS hLlen
  have hnx : ∀ t, finRotate (n + 1) t = t + 1 := finRotate_apply
  have hScsub : ∀ c, subCl cl Tails c ⊆ cl c := fun c => filter_subset _ _
  have hSccard : ∀ c, #(subCl cl Tails c) + #((cl c).filter (· ∈ Tails)) = m := by
    intro c
    have h := card_filter_add_card_filter_not (s := cl c) (fun x => x ∈ Tails)
    rw [hcard c] at h
    simp only [subCl]
    omega
  have hScge : ∀ c, m ≤ e₀ + #(subCl cl Tails c) := fun c => by
    have := hSccard c; have := he₀ c; omega
  have hScR : ∀ c, (m : ℝ) ≤ 2 * #(subCl cl Tails c) ∧ (#(subCl cl Tails c) : ℝ) ≤ m := by
    intro c
    have h1 := hScge c
    have h2 := hSccard c
    constructor
    · have : m ≤ 2 * #(subCl cl Tails c) := by omega
      exact_mod_cast this
    · have : #(subCl cl Tails c) ≤ m := by omega
      exact_mod_cast this
  have hSceq : ∀ c c' x, x ∈ subCl cl Tails c → x ∈ subCl cl Tails c' → c = c' :=
    fun c c' x h h' => eq_of_mem_cl hdisj (hScsub c h) (hScsub c' h')
  have hσmap : ∀ c, ∀ b ∈ subCl cl Tails c, σ b ∈ cl (finRotate (n + 1) c) := fun c b hb =>
    hstep b c (mem_subCl.mp hb).2 (mem_subCl.mp hb).1
  have hNm1 : N₁ ≤ m := by have := le_max_left N₁ N₂; omega
  have hNm2 : N₂ ≤ m := by have := le_max_right N₁ N₂; omega
  -- phase 1: merging through every `S_c`, `c ∈ Ms`
  have key : ∀ W : Finset (Fin (n + 1)), W ⊆ Ms → ∃ π : Equiv.Perm X,
      (∀ x, (∀ c ∈ W, x ∉ subCl cl Tails c) → π x = σ x) ∧
      (∀ c ∈ W, ∀ x ∈ subCl cl Tails c, H'' x (π x) ∧ ∃ b ∈ subCl cl Tails c, π x = σ b) ∧
      (∀ x y, σ.SameCycle x y → π.SameCycle x y) ∧
      (∀ c ∈ W, ∀ x ∈ subCl cl Tails c, ∀ y ∈ subCl cl Tails c, π.SameCycle x y) := by
    intro W
    induction W using Finset.induction_on with
    | empty => exact fun _ => ⟨σ, fun _ _ => rfl, by simp, fun _ _ h => h, by simp⟩
    | insert c W hc ih =>
      intro hsub
      obtain ⟨π, ha, hb, hcc, hd⟩ := ih ((subset_insert _ _).trans hsub)
      have hπS : ∀ x ∈ subCl cl Tails c, π x = σ x := fun x hx => ha x fun c' hc' hx' =>
        hc (by rw [hSceq c c' x hx hx']; exact hc')
      have hC := (hcond c (hsub (mem_insert_self c W))).of_image π
        (fun b hb => by rw [hπS b hb]; exact mem_image_of_mem σ hb)
        (card_image_of_injective _ σ.injective)
      obtain ⟨τ', h1, h2, h3, h4⟩ := hN₁ m π (subCl cl Tails c) H'' hNm1 hdiag (hScR c).1
        (hScR c).2 hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2
      refine ⟨τ', fun x hx => ?_, fun c' hc' x hx => ?_, fun x y h => h1 x y (hcc x y h),
        fun c' hc' x hx y hy => ?_⟩
      · rw [h3 x (hx c (mem_insert_self _ _))]
        exact ha x fun c' hc' => hx c' (mem_insert_of_mem hc')
      · rcases mem_insert.mp hc' with rfl | hc'
        · obtain ⟨hH, b, hb, he⟩ := h4 x hx
          exact ⟨hH, b, hb, by rw [he, hπS b hb]⟩
        · have hxn : x ∉ subCl cl Tails c := fun h =>
            hc (by rw [hSceq c c' x h hx]; exact hc')
          rw [h3 x hxn]
          exact hb c' hc' x hx
      · rcases mem_insert.mp hc' with rfl | hc'
        · exact h2 x hx y hy
        · exact h1 x y (hd c' hc' x hx y hy)
  obtain ⟨τ₁, a1, b1, c1, d1⟩ := key Ms subset_rfl
  -- `τ₁` is a single cycle
  have hSc0 : 0 < #(subCl cl Tails c₀) := by have := hScge c₀; omega
  obtain ⟨x₀, hx₀⟩ := card_pos.mp hSc0
  let Inv : Fin (n + 1) → Prop := fun t =>
    m ≤ e₀ + #((cl t).filter (τ₁.SameCycle x₀ ·))
  have hmeet : ∀ t, Inv t → t ∈ Ms → ∀ y ∈ subCl cl Tails t, τ₁.SameCycle x₀ y := by
    intro t ht htM y hy
    have hF : (cl t).filter (τ₁.SameCycle x₀ ·) ∪ subCl cl Tails t ⊆ cl t :=
      union_subset (filter_subset _ _) (hScsub t)
    have h1 := card_le_card hF
    have h2 := card_union_add_card_inter ((cl t).filter (τ₁.SameCycle x₀ ·)) (subCl cl Tails t)
    have h3 := hScge t
    have h4 : 0 < #((cl t).filter (τ₁.SameCycle x₀ ·) ∩ subCl cl Tails t) := by
      simp only [Inv] at ht; rw [hcard] at h1; omega
    obtain ⟨z, hz⟩ := card_pos.mp h4
    rw [mem_inter, mem_filter] at hz
    exact hz.1.2.trans (d1 t htM z hz.2 y hy)
  have hinv_step : ∀ t, Inv t → Inv (finRotate (n + 1) t) := by
    intro t ht
    show m ≤ e₀ + _
    by_cases htM : t ∈ Ms
    · have hsub : (subCl cl Tails t).image τ₁ ⊆
          (cl (finRotate (n + 1) t)).filter (τ₁.SameCycle x₀ ·) := by
        intro y hy
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
        obtain ⟨-, b', hb', he⟩ := b1 t htM b hb
        rw [mem_filter, he]
        refine ⟨hσmap t b' hb', ?_⟩
        rw [← he]
        exact (hmeet t ht htM b hb).apply_right
      have := card_le_card hsub
      rw [card_image_of_injective _ τ₁.injective] at this
      have := hScge t
      omega
    · have hsub : ((cl t).filter (τ₁.SameCycle x₀ ·)).image τ₁ ⊆
          (cl (finRotate (n + 1) t)).filter (τ₁.SameCycle x₀ ·) := by
        intro y hy
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
        rw [mem_filter] at hb ⊢
        have hbT : b ∉ Tails := fun h => htM (hTMs b h t hb.1)
        have hbS : ∀ c ∈ Ms, b ∉ subCl cl Tails c := fun c hc h =>
          htM (by rw [eq_of_mem_cl hdisj hb.1 (hScsub c h)]; exact hc)
        rw [a1 b hbS]
        refine ⟨hstep b t hbT hb.1, ?_⟩
        rw [← a1 b hbS]
        exact hb.2.apply_right
      have := card_le_card hsub
      rw [card_image_of_injective _ τ₁.injective] at this
      simp only [Inv] at ht
      omega
  have hinv : ∀ j : ℕ, Inv ((fun x : Fin (n + 1) => x + 1)^[j] c₀) := by
    intro j
    induction j with
    | zero =>
      show m ≤ e₀ + #((cl c₀).filter (τ₁.SameCycle x₀ ·))
      have hsub : subCl cl Tails c₀ ⊆ (cl c₀).filter (τ₁.SameCycle x₀ ·) := fun y hy =>
        mem_filter.mpr ⟨hScsub c₀ hy, d1 c₀ hc₀ x₀ hx₀ y hy⟩
      have := card_le_card hsub
      have := hScge c₀
      omega
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have := hinv_step _ ih
      rwa [hnx] at this
  have hO : ∀ c ∈ Ms, ∀ y ∈ subCl cl Tails c, τ₁.SameCycle x₀ y := by
    intro c hc y hy
    obtain ⟨j, hj⟩ := exists_iterate_add_one c₀ c
    exact hmeet c (hj ▸ hinv j) hc y hy
  -- every orbit of `σ` meets some `S_c`
  obtain ⟨rk, hrk⟩ := hrk
  have htail : ∀ r : ℕ, ∀ z ∈ Tails, rk z < r →
      ∃ c ∈ Ms, ∃ y ∈ subCl cl Tails c, σ.SameCycle z y := by
    intro r
    induction r with
    | zero => intro z _ h; omega
    | succ r ih =>
      intro z hz hr
      by_cases hσz : σ z ∈ Tails
      · obtain ⟨c, hc, y, hy, hzy⟩ := ih (σ z) hσz (by have := hrk z hz; omega)
        exact ⟨c, hc, y, hy, (Equiv.Perm.SameCycle.refl σ z).apply_right.trans hzy⟩
      · obtain ⟨t, ht⟩ := hcov (σ z)
        exact ⟨t, hHMs z hz t ht, σ z, mem_subCl.mpr ⟨ht, hσz⟩,
          (Equiv.Perm.SameCycle.refl σ z).apply_right⟩
  have hwalk : ∀ j : ℕ, ∀ z t, z ∈ cl t → (fun x : Fin (n + 1) => x + 1)^[j] t = c₀ →
      ∃ c ∈ Ms, ∃ y ∈ subCl cl Tails c, σ.SameCycle z y := by
    intro j
    induction j with
    | zero =>
      intro z t hz ht
      simp only [Function.iterate_zero, id_eq] at ht
      subst ht
      by_cases hzT : z ∈ Tails
      · exact htail _ z hzT (Nat.lt_succ_self _)
      · exact ⟨t, hc₀, z, mem_subCl.mpr ⟨hz, hzT⟩, Equiv.Perm.SameCycle.refl σ z⟩
    | succ j ih =>
      intro z t hz ht
      by_cases hzT : z ∈ Tails
      · exact htail _ z hzT (Nat.lt_succ_self _)
      · have h1 := hstep z t hzT hz
        rw [hnx] at h1
        rw [Function.iterate_succ_apply] at ht
        obtain ⟨c, hc, y, hy, hzy⟩ := ih (σ z) (t + 1) h1 ht
        exact ⟨c, hc, y, hy, (Equiv.Perm.SameCycle.refl σ z).apply_right.trans hzy⟩
  have hreach : ∀ z, τ₁.SameCycle x₀ z := by
    intro z
    obtain ⟨t, ht⟩ := hcov z
    obtain ⟨j, hj⟩ := exists_iterate_add_one t c₀
    obtain ⟨c, hc, y, hy, hzy⟩ := hwalk j z t ht hj
    exact (hO c hc y hy).trans (c1 z y hzy).symm
  have hsingle : ∀ x y, τ₁.SameCycle x y := fun x y => (hreach x).symm.trans (hreach y)
  -- phase 2: the ordered merge through `S_{c₀}`
  have hC := (hcond c₀ hc₀).of_image τ₁
    (fun b hb => by
      obtain ⟨-, b', hb', he⟩ := b1 c₀ hc₀ b hb
      rw [he]; exact mem_image_of_mem σ hb')
    (card_image_of_injective _ σ.injective)
  obtain ⟨τ, h1, h2, h3, T', hT1, hT2, hT3, hT4⟩ := hN₂ m τ₁ (subCl cl Tails c₀) H'' hNm2 hdiag
    (hScR c₀).1 (hScR c₀).2 hsingle hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2 L hLnd hLS hLlen
  refine ⟨τ, h1, fun x hx => ?_, fun c hc x hx => ?_, T', hT1, hT2, hT3, hT4⟩
  · rw [h2 x (hx c₀ hc₀)]
    exact a1 x hx
  · by_cases hcc : c = c₀
    · subst hcc
      exact (h3 x hx).1
    · have hxn : x ∉ subCl cl Tails c₀ := fun h => hcc (hSceq c c₀ x hx h)
      rw [h2 x hxn]
      exact (b1 c hc x hx).1

end CKLOT
