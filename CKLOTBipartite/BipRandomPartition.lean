/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipQuadSampling
public import CKLOTBipartite.BipMatchings
public import CKLOTTwoCliques.TwoCliques.RandomPartition
public import CKLOTTwoCliques.TwoCliques.Slices

/-!
# Random equipartitions with control of internal edges (memoir Lemma 1.4.7, bipartite use)

`exists_bip_equipartition`: a set `U` with `|U| = K m` (`n ≤ 4|U|`) has a partition into `K` sets
`U₁, …, U_K` of size `m` such that, for two graphs `G`, `F`,

* `d_G(v, Uᵢ) = (d_G(v, U) ± ηn)/K` and `d_F(v, Uᵢ) = (d_F(v, U) ± ηn)/K` (Lemma 1.4.7 (ii), (vi));
* `e(Uᵢ, R) = (e(U, R) ± ε₂ max{n, e(U, R)})/K` if `d(u, R) ≤ εn` on `U` (Lemma 1.4.7 (v));
* `2e(Uᵢ) = (2e(U) ± ε₂ max{n, 2e(U)})/K²` and `e(Uᵢ, Uⱼ) = (2e(U) ± ε₂ max{n, 2e(U)})/K²`
  (`i ≠ j`) if `Δ(G[U]) ≤ δn` (Lemma 1.4.7 (iii), (iv); counted with ordered pairs).

Proof: a uniformly random permutation applied to a fixed equipartition
(`exists_permutation_avoiding` of PALOMAR-2026-11-22-000032, with bad events for the single blocks
and for the unions of two blocks); degrees by the profile threshold of 000032, `e(Uᵢ, R)` by
Chebyshev (`probability_weighted_dev_le`), internal edges by the second moment
(`probability_pairs_dev_le`).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore OverfullWork.UniformSubsetSampling

set_option linter.unusedSectionVars false

universe u

/-- The mean of the internal pairs of a block of size `c m` versus `c²/K²`. -/
theorem mu_pairs_dev {K m c : ℕ} (hc1 : 1 ≤ c) (hcK : c ≤ K) (hKm : 2 ≤ K * m) {E : ℝ}
    (hE : 0 ≤ E) :
    |((c * m : ℕ) : ℝ) * (((c * m : ℕ) : ℝ) - 1) /
        (((K * m : ℕ) : ℝ) * (((K * m : ℕ) : ℝ) - 1)) * E - (c : ℝ) ^ 2 * E / (K : ℝ) ^ 2| ≤
      c * E / (K * (((K * m : ℕ) : ℝ) - 1)) := by
  have hK0 : 0 < K := by omega
  have hK : (0 : ℝ) < K := by exact_mod_cast hK0
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hKm; omega
    · exact h
  have hm : (0 : ℝ) < m := by exact_mod_cast hm0
  have hKm1 : (0 : ℝ) < ((K * m : ℕ) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ((K * m : ℕ) : ℝ) := by exact_mod_cast hKm
    linarith
  have hKmR : (0 : ℝ) < ((K * m : ℕ) : ℝ) := by linarith
  have key : ((c * m : ℕ) : ℝ) * (((c * m : ℕ) : ℝ) - 1) /
        (((K * m : ℕ) : ℝ) * (((K * m : ℕ) : ℝ) - 1)) * E - (c : ℝ) ^ 2 * E / (K : ℝ) ^ 2 =
      (c : ℝ) * ((c : ℝ) - K) * E / ((K : ℝ) ^ 2 * (((K * m : ℕ) : ℝ) - 1)) := by
    have h1 : ((K * m : ℕ) : ℝ) - 1 ≠ 0 := hKm1.ne'
    have h2 : ((K * m : ℕ) : ℝ) ≠ 0 := hKmR.ne'
    rw [div_mul_eq_mul_div, div_sub_div _ _ (mul_ne_zero h2 h1) (by positivity),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h2 h1) (by positivity)) (by positivity)]
    push_cast
    ring
  have hden : (0 : ℝ) < (K : ℝ) ^ 2 * (((K * m : ℕ) : ℝ) - 1) := by positivity
  rw [key, abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by positivity)]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hcK' : (c : ℝ) ≤ K := by exact_mod_cast hcK
  have hcK2 : |(c : ℝ) - K| ≤ K := by
    rw [abs_le]; constructor <;> linarith
  have h1 : |(c : ℝ) * ((c : ℝ) - K) * E| ≤ c * K * E := by
    rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hE]
    have := mul_le_mul_of_nonneg_left hcK2 hc0
    nlinarith
  have h2 : 0 ≤ (K : ℝ) * (((K * m : ℕ) : ℝ) - 1) := by positivity
  calc |(c : ℝ) * ((c : ℝ) - K) * E| * ((K : ℝ) * (((K * m : ℕ) : ℝ) - 1))
      ≤ c * K * E * ((K : ℝ) * (((K * m : ℕ) : ℝ) - 1)) := mul_le_mul_of_nonneg_right h1 h2
    _ = c * E * ((K : ℝ) ^ 2 * (((K * m : ℕ) : ℝ) - 1)) := by ring

/-- Probabilities are monotone in the event. -/
theorem probability_mono {W : Type*} [Fintype W] (k : ℕ) {P Q : Finset W → Prop}
    (h : ∀ X, P X → Q X) : probability k P ≤ probability k Q := by
  classical
  unfold probability
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun X hX => by
    rw [mem_filter] at hX ⊢; exact ⟨hX.1, h X hX.2⟩

theorem probability_false {W : Type*} [Fintype W] (k : ℕ) :
    probability k (fun _ : Finset W => False) = 0 := by
  classical
  unfold probability
  simp

/-! ### Transfer between `U` and its subtype -/

section Transfer

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (U : Finset V)

open scoped Classical in
theorem nIn_map_subtype (X : Finset {x // x ∈ U}) (v : V) :
    neighboursIn G (X.map (Function.Embedding.subtype _)) v = #(X.filter fun x => G.Adj v x.1) := by
  unfold neighboursIn
  rw [← card_map (Function.Embedding.subtype (· ∈ U))]
  congr 1
  ext y
  simp only [mem_filter, SimpleGraph.mem_neighborFinset, mem_map, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨hadj, z, hz, rfl⟩; exact ⟨z, ⟨hz, hadj⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hadj⟩, rfl⟩; exact ⟨hadj, z, hz, rfl⟩

theorem univ_map_subtype_eq : (univ : Finset {x // x ∈ U}).map (Function.Embedding.subtype _) = U := by
  ext y
  simp only [mem_map, mem_univ, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨z, rfl⟩; exact z.2
  · intro hy; exact ⟨⟨y, hy⟩, rfl⟩

theorem card_pairs_map_subtype_left (X : Finset {x // x ∈ U}) (R : Finset V) :
    #(pairs G (X.map (Function.Embedding.subtype _)) R) = ∑ x ∈ X, neighboursIn G R x.1 := by
  rw [card_pairs, sum_map]
  rfl

open scoped Classical in
theorem card_pairs_map_subtype (X Y : Finset {x // x ∈ U}) :
    #(pairs G (X.map (Function.Embedding.subtype _)) (Y.map (Function.Embedding.subtype _))) =
      #(((univ : Finset ({x // x ∈ U} × {x // x ∈ U})).filter fun p => G.Adj p.1.1 p.2.1).filter
        fun p => p.1 ∈ X ∧ p.2 ∈ Y) := by
  let f : ({x // x ∈ U} × {x // x ∈ U}) ↪ V × V :=
    (Function.Embedding.subtype (· ∈ U)).prodMap (Function.Embedding.subtype (· ∈ U))
  rw [← card_map f]
  congr 1
  ext ⟨a, b⟩
  simp only [mem_pairs, mem_map, mem_filter, mem_univ, true_and, f,
    Function.Embedding.coe_prodMap, Function.Embedding.coe_subtype, Prod.map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hadj⟩
    exact ⟨(x, y), ⟨hadj, hx, hy⟩, rfl, rfl⟩
  · rintro ⟨⟨x, y⟩, ⟨hadj, hx, hy⟩, rfl, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hadj⟩

end Transfer

set_option maxHeartbeats 1000000 in
/-- **Lemma 1.4.7** (the parts used in the bipartite case). -/
theorem exists_bip_equipartition (K : ℕ) (hK : 0 < K) (η ε₂ : ℝ) (hη : 0 < η) (hε₂ : 0 < ε₂) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G F : SimpleGraph V)
      [DecidableRel G.Adj] [DecidableRel F.Adj] (U R : Finset V) (m : ℕ) (ε δ : ℝ),
      N₀ ≤ #U → #U = K * m → Fintype.card V ≤ 4 * #U → 0 ≤ ε → 0 ≤ δ →
      4 * (K : ℝ) ^ 2 * ε ≤ ε₂ ^ 2 → 2048 * (K : ℝ) ^ 6 * δ ≤ ε₂ ^ 2 →
      (∀ u ∈ U, (neighboursIn G R u : ℝ) ≤ ε * Fintype.card V) →
      (∀ u ∈ U, (neighboursIn G U u : ℝ) ≤ δ * Fintype.card V) →
      ∃ Ucl : Fin K → Finset V, (∀ i, Ucl i ⊆ U) ∧ (∀ i i', i ≠ i' → Disjoint (Ucl i) (Ucl i')) ∧
        (∀ u ∈ U, ∃ i, u ∈ Ucl i) ∧ (∀ i, #(Ucl i) = m) ∧
        (∀ v i, |(neighboursIn G (Ucl i) v : ℝ) - neighboursIn G U v / K| ≤
          η * Fintype.card V / K) ∧
        (∀ v i, |(neighboursIn F (Ucl i) v : ℝ) - neighboursIn F U v / K| ≤
          η * Fintype.card V / K) ∧
        (∀ i, |(#(pairs G (Ucl i) R) : ℝ) - #(pairs G U R) / K| ≤
          ε₂ * max (Fintype.card V : ℝ) (#(pairs G U R)) / K) ∧
        (∀ i, |(#(pairs G (Ucl i) (Ucl i)) : ℝ) - #(pairs G U U) / (K : ℝ) ^ 2| ≤
          ε₂ * max (Fintype.card V : ℝ) (#(pairs G U U)) / (K : ℝ) ^ 2) ∧
        (∀ i j, i ≠ j → |(#(pairs G (Ucl i) (Ucl j)) : ℝ) - #(pairs G U U) / (K : ℝ) ^ 2| ≤
          ε₂ * max (Fintype.card V : ℝ) (#(pairs G U U)) / (K : ℝ) ^ 2) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨N₁, hN₁⟩ := exists_uniform_profile_threshold.{u, u} 8 (η / K) (by norm_num)
    (div_pos hη hKR)
  refine ⟨max N₁ (max (4 * K + 2) (⌈8 * K / ε₂⌉₊ + 2)), ?_⟩
  intro V _ _ G F _ _ U R m ε δ hN hUm hVU hε hδ hεK hδK hR hΔU
  classical
  set n := Fintype.card V with hn
  set W := {x // x ∈ U}
  have hW : Fintype.card W = #U := Fintype.card_coe U
  have hU2 : 4 * K + 2 ≤ #U := le_of_max_le_left (le_of_max_le_right hN)
  have hU3 : ⌈8 * K / ε₂⌉₊ + 2 ≤ #U := le_of_max_le_right (le_of_max_le_right hN)
  have hUR : (0 : ℝ) < #U := by
    have : (2 : ℝ) ≤ #U := by exact_mod_cast (by omega : 2 ≤ #U)
    linarith
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hUm; omega
    · exact h
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmU : (m : ℝ) / #U = 1 / K := by
    rw [hUm]; push_cast; field_simp
  have hUn : (#U : ℝ) ≤ n := by exact_mod_cast card_le_univ U
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hUR hUn
  have hUbig : 8 * (K : ℝ) / ε₂ + 1 ≤ ((#U : ℕ) : ℝ) - 1 := by
    have h1 := Nat.le_ceil (8 * (K : ℝ) / ε₂)
    have h2 : ((⌈8 * (K : ℝ) / ε₂⌉₊ + 2 : ℕ) : ℝ) ≤ #U := by exact_mod_cast hU3
    push_cast at h2
    linarith
  -- the fixed equipartition of `W`
  have hcardW : Fintype.card W = Fintype.card (Fin K × Fin m) := by
    rw [hW, hUm, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  let e := Fintype.equivOfCardEq hcardW
  let blk : Fin K → Finset W := fun i => univ.filter fun x => (e x).1 = i
  have hblk : ∀ i, #(blk i) = m := by
    intro i
    let ei : Fin m ↪ W := ⟨fun j => e.symm (i, j), fun j k h => by
      have h' := e.symm.injective h
      rw [Prod.mk.injEq] at h'
      exact h'.2⟩
    have : blk i = (univ : Finset (Fin m)).map ei := by
      ext x
      simp only [blk, mem_filter, mem_univ, true_and, mem_map]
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
  have hblkd : ∀ i j, i ≠ j → Disjoint (blk i) (blk j) := by
    intro i j hij
    rw [disjoint_left]
    intro x h1 h2
    simp only [blk, mem_filter, mem_univ, true_and] at h1 h2
    exact hij (h1.symm.trans h2)
  -- the events
  let prof : V × Bool → Finset W := fun q =>
    univ.filter fun x : W => if q.2 then G.Adj q.1 x.1 else F.Adj q.1 x.1
  let bad1 : Finset W → Prop := fun X => ∃ q, η / K * (Fintype.card W : ℝ) ≤
    |((X ∩ prof q).card : ℝ) - ((m : ℝ) / (Fintype.card W : ℝ)) * ((prof q).card : ℝ)|
  let wt : W → ℝ := fun x => neighboursIn G R x.1
  set t₂ : ℝ := ε₂ * max (n : ℝ) (#(pairs G U R)) / K with ht₂
  have ht₂0 : 0 < t₂ := div_pos (mul_pos hε₂ (lt_max_of_lt_left hn0)) hKR
  let bad2 : Finset W → Prop := fun X =>
    t₂ ≤ |∑ x ∈ X, wt x - (m : ℝ) / Fintype.card W * ∑ x, wt x|
  set E : Finset (W × W) := univ.filter fun p : W × W => G.Adj p.1.1 p.2.1 with hEdef
  have hEne : ∀ p ∈ E, p.1 ≠ p.2 := by
    intro p hp h
    rw [hEdef, mem_filter] at hp
    exact hp.2.ne (congrArg Subtype.val h)
  have hEU : #(pairs G U U) = #E := by
    have := card_pairs_map_subtype G U univ univ
    rw [univ_map_subtype_eq] at this
    rw [this]
    congr 1
    exact filter_true_of_mem fun p _ => ⟨mem_univ _, mem_univ _⟩
  set M : ℝ := max (n : ℝ) (#E) with hM
  have hM0 : 0 < M := lt_max_of_lt_left hn0
  have hnM : (n : ℝ) ≤ M := le_max_left _ _
  have hEM : (#E : ℝ) ≤ M := le_max_right _ _
  set Δ : ℕ := 2 * ⌊δ * n⌋₊ with hΔ
  have hΔR : (Δ : ℝ) ≤ 2 * δ * n := by
    rw [hΔ]; push_cast
    have := Nat.floor_le (mul_nonneg hδ hn0.le)
    linarith
  have hΔE : ∀ v : W, #(E.filter fun p => p.1 = v ∨ p.2 = v) ≤ Δ := by
    intro v
    have hfl : neighboursIn G U v.1 ≤ ⌊δ * n⌋₊ := Nat.le_floor (hΔU v.1 v.2)
    have hsub : E.filter (fun p => p.1 = v ∨ p.2 = v) ⊆
        (E.filter fun p => p.1 = v) ∪ (E.filter fun p => p.2 = v) := by
      intro p hp; simp only [mem_filter, mem_union] at hp ⊢; tauto
    have h1 : #(E.filter fun p => p.1 = v) ≤ neighboursIn G U v.1 := by
      unfold neighboursIn
      refine card_le_card_of_injOn (fun p => p.2.1) ?_ ?_
      · intro p hp
        have hp' := mem_coe.1 hp
        rw [mem_filter, hEdef, mem_filter] at hp'
        refine mem_coe.2 (mem_filter.2 ⟨?_, p.2.2⟩)
        rw [SimpleGraph.mem_neighborFinset, ← hp'.2]
        exact hp'.1.2
      · intro p hp q hq h
        have hp' := mem_filter.1 (mem_coe.1 hp)
        have hq' := mem_filter.1 (mem_coe.1 hq)
        exact Prod.ext (hp'.2.trans hq'.2.symm) (Subtype.ext h)
    have h2 : #(E.filter fun p => p.2 = v) ≤ neighboursIn G U v.1 := by
      unfold neighboursIn
      refine card_le_card_of_injOn (fun p => p.1.1) ?_ ?_
      · intro p hp
        have hp' := mem_coe.1 hp
        rw [mem_filter, hEdef, mem_filter] at hp'
        refine mem_coe.2 (mem_filter.2 ⟨?_, p.1.2⟩)
        rw [SimpleGraph.mem_neighborFinset, ← hp'.2]
        exact hp'.1.2.symm
      · intro p hp q hq h
        have hp' := mem_filter.1 (mem_coe.1 hp)
        have hq' := mem_filter.1 (mem_coe.1 hq)
        exact Prod.ext (Subtype.ext h) (hp'.2.trans hq'.2.symm)
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  set NW : ℝ := (Fintype.card W : ℝ) with hNW
  let μ : ℕ → ℝ := fun s => (s : ℝ) * ((s : ℝ) - 1) / (NW * (NW - 1)) * #E
  set t₄ : ℝ := ε₂ * M / (8 * (K : ℝ) ^ 2) with ht₄
  set t₃ : ℝ := ε₂ * M / (4 * (K : ℝ) ^ 2) with ht₃
  have ht₄0 : 0 < t₄ := by positivity
  have ht₃0 : 0 < t₃ := by positivity
  let bad4 : Finset W → Prop := fun X => t₄ ≤ |(pairsIn E X : ℝ) - μ m|
  let ι := Fin K ⊕ (Fin K × Fin K)
  let blocks : ι → Finset W := Sum.elim blk fun p => blk p.1 ∪ blk p.2
  let bad : ι → Finset W → Prop := Sum.elim (fun _ X => bad1 X ∨ bad2 X ∨ bad4 X)
    fun p X => p.1 ≠ p.2 ∧ t₃ ≤ |(pairsIn E X : ℝ) - μ (2 * m)|
  -- probabilities
  have hWN : 2 ≤ Fintype.card W := by rw [hW]; omega
  have hmW : m ≤ Fintype.card W := by rw [hW, hUm]; exact Nat.le_mul_of_pos_left m hK
  have hP1 : probability m bad1 ≤ 1 / (Fintype.card W : ℝ) ^ 2 := by
    have hJ : (Fintype.card (V × Bool) : ℝ) ≤ 8 * (Fintype.card W : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_bool, hW]
      have : (n : ℝ) ≤ 4 * #U := by exact_mod_cast hVU
      push_cast; linarith
    convert hN₁ prof m (by rw [hW]; exact le_of_max_le_left hN) hmW hJ using 8
    all_goals (congr 2; ext y; simp only [Finset.mem_inter])
  have hP2 : probability m bad2 ≤ ε * K / ε₂ ^ 2 := by
    have h := probability_weighted_dev_le m hWN hmW wt ht₂0
    refine h.trans ?_
    rw [hW, hmU]
    have hsumwt : ∑ x, wt x = #(pairs G U R) := by
      rw [card_pairs]; push_cast
      exact Finset.sum_coe_sort U fun u => (neighboursIn G R u : ℝ)
    set ER : ℝ := (#(pairs G U R) : ℝ) with hER
    have hER0 : 0 ≤ ER := Nat.cast_nonneg _
    have hQ : ∑ x, wt x ^ 2 ≤ ε * n * ER := by
      rw [← hsumwt, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h0 : 0 ≤ wt x := Nat.cast_nonneg _
      have h1 : wt x ≤ ε * n := hR x.1 x.2
      nlinarith
    set M2 : ℝ := max (n : ℝ) ER
    have hM20 : 0 < M2 := lt_max_of_lt_left hn0
    have hnE : (n : ℝ) * ER ≤ M2 ^ 2 := by
      have := le_max_left (n : ℝ) ER
      have := le_max_right (n : ℝ) ER
      nlinarith
    show 1 / (K : ℝ) * (∑ x, wt x ^ 2) / (ε₂ * M2 / K) ^ 2 ≤ ε * K / ε₂ ^ 2
    rw [div_pow, mul_pow, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hQ' : 1 / (K : ℝ) * (∑ x, wt x ^ 2) * (K : ℝ) ^ 2 ≤ ε * n * ER * K := by
      have : 1 / (K : ℝ) * (∑ x, wt x ^ 2) * (K : ℝ) ^ 2 = (∑ x, wt x ^ 2) * K := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right hQ hKR.le
    have hεK0 : 0 ≤ ε * K := mul_nonneg hε hKR.le
    calc 1 / (K : ℝ) * (∑ x, wt x ^ 2) * (K : ℝ) ^ 2 * ε₂ ^ 2
        ≤ ε * n * ER * K * ε₂ ^ 2 := mul_le_mul_of_nonneg_right hQ' (sq_nonneg _)
      _ = ε * K * (n * ER) * ε₂ ^ 2 := by ring
      _ ≤ ε * K * M2 ^ 2 * ε₂ ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left hnE hεK0
      _ = ε * K * (ε₂ ^ 2 * M2 ^ 2) := by ring
  have hEn : 2 * Δ * (#E : ℝ) ≤ 4 * δ * M ^ 2 := by
    have hE0 : (0 : ℝ) ≤ #E := Nat.cast_nonneg _
    have h0 : (n : ℝ) * #E ≤ M * M := mul_le_mul hnM hEM hE0 hM0.le
    have h1 : 2 * (Δ : ℝ) * #E ≤ 2 * (2 * δ * n) * #E :=
      mul_le_mul_of_nonneg_right (by linarith) hE0
    have h2 : 4 * δ * ((n : ℝ) * #E) ≤ 4 * δ * (M * M) :=
      mul_le_mul_of_nonneg_left h0 (by positivity)
    have e1 : 2 * (2 * δ * (n : ℝ)) * #E = 4 * δ * ((n : ℝ) * #E) := by ring
    have e2 : 4 * δ * (M * M) = 4 * δ * M ^ 2 := by ring
    linarith
  have hP4 : probability m bad4 ≤ 256 * δ * (K : ℝ) ^ 4 / ε₂ ^ 2 := by
    refine (probability_pairs_dev_le m hWN hmW E hEne Δ (fun v => by convert hΔE v) ht₄0).trans ?_
    calc 2 * (Δ : ℝ) * #E / t₄ ^ 2 ≤ 4 * δ * M ^ 2 / t₄ ^ 2 :=
          div_le_div_of_nonneg_right hEn (sq_nonneg _)
      _ = 256 * δ * (K : ℝ) ^ 4 / ε₂ ^ 2 := by
          rw [ht₄]; field_simp; ring
  have hP3 : ∀ i j : Fin K, i ≠ j → probability (2 * m)
      (fun X => t₃ ≤ |(pairsIn E X : ℝ) - μ (2 * m)|) ≤ 64 * δ * (K : ℝ) ^ 4 / ε₂ ^ 2 := by
    intro i j hij
    have hK2 : 2 ≤ K := by
      by_contra h
      push Not at h
      have : K = 1 := by omega
      subst this
      exact hij (Subsingleton.elim i j)
    have h2m : 2 * m ≤ Fintype.card W := by rw [hW, hUm]; exact Nat.mul_le_mul_right m hK2
    refine (probability_pairs_dev_le (2 * m) hWN h2m E hEne Δ (fun v => by convert hΔE v)
      ht₃0).trans ?_
    calc 2 * (Δ : ℝ) * #E / t₃ ^ 2 ≤ 4 * δ * M ^ 2 / t₃ ^ 2 :=
          div_le_div_of_nonneg_right hEn (sq_nonneg _)
      _ = 64 * δ * (K : ℝ) ^ 4 / ε₂ ^ 2 := by
          rw [ht₃]; field_simp; ring
  have hBad : (∑ x : ι, probability (blocks x).card (bad x)) < 1 := by
    rw [Fintype.sum_sum_type]
    have hone : ∀ i : Fin K, probability (blocks (Sum.inl i)).card (bad (Sum.inl i)) ≤
        1 / (Fintype.card W : ℝ) ^ 2 + ε * K / ε₂ ^ 2 + 256 * δ * (K : ℝ) ^ 4 / ε₂ ^ 2 := by
      intro i
      show probability (blk i).card (fun X => bad1 X ∨ bad2 X ∨ bad4 X) ≤ _
      rw [hblk i]
      refine (probability_or_le m _ _).trans ?_
      have := (probability_or_le m bad2 bad4)
      linarith
    have htwo : ∀ p : Fin K × Fin K, probability (blocks (Sum.inr p)).card (bad (Sum.inr p)) ≤
        64 * δ * (K : ℝ) ^ 4 / ε₂ ^ 2 := by
      rintro ⟨i, j⟩
      show probability (blk i ∪ blk j).card
        (fun X => (i, j).1 ≠ (i, j).2 ∧ t₃ ≤ |(pairsIn E X : ℝ) - μ (2 * m)|) ≤ _
      by_cases hij : i = j
      · subst hij
        refine (probability_mono _ fun X hX => hX.1 rfl).trans ?_
        rw [probability_false]
        positivity
      · rw [card_union_of_disjoint (hblkd i j hij), hblk i, hblk j, ← two_mul]
        exact (probability_mono _ fun X hX => hX.2).trans (hP3 i j hij)
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin K))) => hone i
    have h2 := Finset.sum_le_sum fun p (_ : p ∈ (univ : Finset (Fin K × Fin K))) => htwo p
    simp only [sum_const, card_univ, Fintype.card_fin, Fintype.card_prod, nsmul_eq_mul] at h1 h2
    have hWK : (K : ℝ) * (1 / (Fintype.card W : ℝ) ^ 2) ≤ 1 / 4 := by
      rw [hW]
      have hU4 : (4 * K + 2 : ℝ) ≤ #U := by exact_mod_cast hU2
      have hU1 : (1 : ℝ) ≤ #U := by linarith
      have hUsq : (#U : ℝ) ≤ (#U : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hU1 (by linarith : (0 : ℝ) ≤ #U)
        rw [sq]; linarith
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hεK' : (K : ℝ) * (ε * K / ε₂ ^ 2) ≤ 1 / 4 := by
      have e : (K : ℝ) * (ε * K / ε₂ ^ 2) = (K : ℝ) ^ 2 * ε / ε₂ ^ 2 := by ring
      rw [e, div_le_iff₀ (by positivity)]
      linarith
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hK56 : (K : ℝ) ^ 5 ≤ (K : ℝ) ^ 6 := pow_le_pow_right₀ hK1 (by norm_num)
    have hδK' : (K : ℝ) * (256 * δ * (K : ℝ) ^ 4 / ε₂ ^ 2) ≤ 1 / 8 := by
      have e : (K : ℝ) * (256 * δ * (K : ℝ) ^ 4 / ε₂ ^ 2) = 256 * (δ * (K : ℝ) ^ 5) / ε₂ ^ 2 := by
        ring
      rw [e, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hK56 hδ
      linarith
    have hδK'' : ((K : ℝ) * K) * (64 * δ * (K : ℝ) ^ 4 / ε₂ ^ 2) ≤ 1 / 32 := by
      have e : ((K : ℝ) * K) * (64 * δ * (K : ℝ) ^ 4 / ε₂ ^ 2) = 64 * (δ * (K : ℝ) ^ 6) / ε₂ ^ 2 := by
        ring
      rw [e, div_le_iff₀ (by positivity)]
      linarith
    push_cast at h1 h2
    have e1 : (K : ℝ) * (1 / (Fintype.card W : ℝ) ^ 2 + ε * K / ε₂ ^ 2 +
        256 * δ * (K : ℝ) ^ 4 / ε₂ ^ 2) = (K : ℝ) * (1 / (Fintype.card W : ℝ) ^ 2) +
        (K : ℝ) * (ε * K / ε₂ ^ 2) + (K : ℝ) * (256 * δ * (K : ℝ) ^ 4 / ε₂ ^ 2) := by ring
    linarith
  obtain ⟨π, hπ⟩ := exists_permutation_avoiding blocks bad hBad
  let emb : W ↪ V := Function.Embedding.subtype _
  let B : Fin K → Finset W := fun i => (blk i).map π.toEmbedding
  have hB : ∀ i, #(B i) = m := fun i => by rw [card_map, hblk i]
  have hBd : ∀ i j, i ≠ j → Disjoint (B i) (B j) := fun i j hij =>
    (disjoint_map π.toEmbedding).2 (hblkd i j hij)
  have hgood1 : ∀ i, ¬ (bad1 (B i) ∨ bad2 (B i) ∨ bad4 (B i)) := fun i => hπ (Sum.inl i)
  have hgood3 : ∀ i j, i ≠ j → ¬ t₃ ≤ |(pairsIn E (B i ∪ B j) : ℝ) - μ (2 * m)| := by
    intro i j hij h
    have := hπ (Sum.inr (i, j))
    simp only [bad, blocks, Sum.elim_inr, map_union] at this
    exact this ⟨hij, h⟩
  have hKm1 : (8 * (K : ℝ)) / ε₂ ≤ ((K * m : ℕ) : ℝ) - 1 := by
    have : ((K * m : ℕ) : ℝ) = #U := by rw [hUm]
    rw [this]; linarith
  have hpos : (0 : ℝ) < ((K * m : ℕ) : ℝ) - 1 := by
    have : (0 : ℝ) < 8 * K / ε₂ := by positivity
    linarith
  have h8 : 8 * (K : ℝ) ≤ ε₂ * (((K * m : ℕ) : ℝ) - 1) := by
    rw [div_le_iff₀ hε₂] at hKm1; linarith
  have hE0 : (0 : ℝ) ≤ #E := Nat.cast_nonneg _
  have hNWe : NW = ((K * m : ℕ) : ℝ) := by rw [hNW, hW, hUm]
  have hdevc : ∀ c : ℕ, c ≤ 2 → (c : ℝ) * #E / (K * (((K * m : ℕ) : ℝ) - 1)) ≤
      ε₂ * M / (4 * (K : ℝ) ^ 2) := by
    intro c hc
    have hc' : (c : ℝ) ≤ 2 := by exact_mod_cast hc
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : (c : ℝ) * #E * (4 * (K : ℝ) ^ 2) ≤ 8 * K * (#E * K) := by
      have : (c : ℝ) * #E ≤ 2 * #E := mul_le_mul_of_nonneg_right hc' hE0
      nlinarith [sq_nonneg (K : ℝ)]
    have e2 : 8 * (K : ℝ) * (#E * K) ≤ ε₂ * (((K * m : ℕ) : ℝ) - 1) * (#E * K) :=
      mul_le_mul_of_nonneg_right h8 (mul_nonneg hE0 hKR.le)
    have e3 : ε₂ * (((K * m : ℕ) : ℝ) - 1) * (#E * K) ≤ ε₂ * M * (K * (((K * m : ℕ) : ℝ) - 1)) := by
      have := mul_le_mul_of_nonneg_left hEM (mul_nonneg (mul_nonneg hε₂.le hpos.le) hKR.le)
      nlinarith
    linarith
  have hsingle : ∀ i, |(pairsIn E (B i) : ℝ) - #E / (K : ℝ) ^ 2| ≤ ε₂ * M / (4 * (K : ℝ) ^ 2) := by
    intro i
    have hg := hgood1 i
    simp only [bad4, not_or, not_le] at hg
    have h := hg.2.2
    have hmu := mu_pairs_dev (K := K) (m := m) (c := 1) le_rfl (by omega)
      (by rw [← hUm]; omega) hE0
    have hμm : μ m = ((1 * m : ℕ) : ℝ) * (((1 * m : ℕ) : ℝ) - 1) /
        (((K * m : ℕ) : ℝ) * (((K * m : ℕ) : ℝ) - 1)) * #E := by
      simp only [μ, hNWe, one_mul]
    have e3 : (#E : ℝ) / (K : ℝ) ^ 2 = ((1 : ℕ) : ℝ) ^ 2 * #E / (K : ℝ) ^ 2 := by simp
    rw [e3]
    calc |(pairsIn E (B i) : ℝ) - ((1 : ℕ) : ℝ) ^ 2 * #E / (K : ℝ) ^ 2|
        ≤ |(pairsIn E (B i) : ℝ) - μ m| + |μ m - ((1 : ℕ) : ℝ) ^ 2 * #E / (K : ℝ) ^ 2| :=
          abs_sub_le _ _ _
      _ ≤ t₄ + ε₂ * M / (4 * (K : ℝ) ^ 2) / 2 := by
          refine add_le_add (le_of_lt h) ?_
          rw [hμm]
          refine hmu.trans ?_
          have := hdevc 1 (by norm_num)
          have h' : ((1 : ℕ) : ℝ) * #E / (K * (((K * m : ℕ) : ℝ) - 1)) =
              2 * (#E / (K * (((K * m : ℕ) : ℝ) - 1))) / 2 := by push_cast; ring
          have h2 := hdevc 2 le_rfl
          have h2' : ((2 : ℕ) : ℝ) * #E / (K * (((K * m : ℕ) : ℝ) - 1)) =
              2 * (#E / (K * (((K * m : ℕ) : ℝ) - 1))) := by push_cast; ring
          rw [h2'] at h2
          rw [h']
          linarith
      _ = ε₂ * M / (4 * (K : ℝ) ^ 2) := by
          rw [ht₄]; field_simp; ring
  refine ⟨fun i => (B i).map emb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    exact y.2
  · intro i i' hii'
    exact (disjoint_map emb).2 (hBd i i' hii')
  · intro u hu
    set y := π.symm ⟨u, hu⟩
    refine ⟨(e y).1, mem_map.2 ⟨⟨u, hu⟩, mem_map.2 ⟨y, ?_, ?_⟩, rfl⟩⟩
    · simp [blk]
    · simp [y]
  · intro i; rw [card_map, hB i]
  · -- degrees in `G`
    intro v i
    have hg := hgood1 i
    simp only [bad1, not_or, not_exists, not_le] at hg
    have h := hg.1 (v, true)
    have e1 : (neighboursIn G ((B i).map emb) v : ℝ) = ((B i ∩ prof (v, true)).card : ℝ) := by
      rw [nIn_map_subtype]
      congr 2 <;> (ext y; simp [prof])
    have e2 : (neighboursIn G U v : ℝ) = ((prof (v, true)).card : ℝ) := by
      have := nIn_map_subtype G U univ v
      rw [univ_map_subtype_eq] at this
      rw [this]
      congr 2 <;> (ext y; simp [prof])
    rw [e1, e2, div_eq_mul_one_div ((prof (v, true)).card : ℝ) (K : ℝ),
      mul_comm _ (1 / (K : ℝ)), ← hmU, ← hW]
    have hb : η / K * (Fintype.card W : ℝ) ≤ η * n / K := by
      rw [hW, div_mul_eq_mul_div, mul_comm η, mul_comm η]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hUn hη.le) hKR.le
    exact (le_of_lt h).trans hb
  · -- degrees in `F`
    intro v i
    have hg := hgood1 i
    simp only [bad1, not_or, not_exists, not_le] at hg
    have h := hg.1 (v, false)
    have e1 : (neighboursIn F ((B i).map emb) v : ℝ) = ((B i ∩ prof (v, false)).card : ℝ) := by
      rw [nIn_map_subtype]
      congr 2 <;> (ext y; simp [prof])
    have e2 : (neighboursIn F U v : ℝ) = ((prof (v, false)).card : ℝ) := by
      have := nIn_map_subtype F U univ v
      rw [univ_map_subtype_eq] at this
      rw [this]
      congr 2 <;> (ext y; simp [prof])
    rw [e1, e2, div_eq_mul_one_div ((prof (v, false)).card : ℝ) (K : ℝ),
      mul_comm _ (1 / (K : ℝ)), ← hmU, ← hW]
    have hb : η / K * (Fintype.card W : ℝ) ≤ η * n / K := by
      rw [hW, div_mul_eq_mul_div, mul_comm η, mul_comm η]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hUn hη.le) hKR.le
    exact (le_of_lt h).trans hb
  · -- `e(Uᵢ, R)`
    intro i
    have hg := hgood1 i
    simp only [bad2, not_or, not_le] at hg
    have h := hg.2.1
    have hsumwt : ∑ x, wt x = #(pairs G U R) := by
      rw [card_pairs]; push_cast
      exact Finset.sum_coe_sort U fun u => (neighboursIn G R u : ℝ)
    have e1 : (#(pairs G ((B i).map emb) R) : ℝ) = ∑ x ∈ B i, wt x := by
      rw [card_pairs_map_subtype_left]; push_cast; rfl
    have h' := le_of_lt h
    rw [hsumwt, hW, hmU] at h'
    have e2 : (#(pairs G U R) : ℝ) / K = 1 / K * #(pairs G U R) := by ring
    rw [e1, e2]
    exact h'
  · -- `2e(Uᵢ)`
    intro i
    have e1 : (#(pairs G ((B i).map emb) ((B i).map emb)) : ℝ) = pairsIn E (B i) := by
      rw [card_pairs_map_subtype]; unfold pairsIn; convert rfl
    rw [e1, hEU]
    have := hsingle i
    have : ε₂ * M / (4 * (K : ℝ) ^ 2) ≤ ε₂ * M / (K : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ ε₂ * M * (K : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  · -- `e(Uᵢ, Uⱼ)`
    intro i j hij
    have hd := (disjoint_map emb).2 (hBd i j hij)
    have hZ : (#(pairs G (((B i).map emb) ∪ ((B j).map emb)) (((B i).map emb) ∪ ((B j).map emb))) : ℝ)
        = pairsIn E (B i ∪ B j) := by
      rw [← map_union, card_pairs_map_subtype]; unfold pairsIn; convert rfl
    have hsplit : #(pairs G (((B i).map emb) ∪ ((B j).map emb)) (((B i).map emb) ∪ ((B j).map emb))) =
        #(pairs G ((B i).map emb) ((B i).map emb)) + #(pairs G ((B j).map emb) ((B j).map emb)) +
          2 * #(pairs G ((B i).map emb) ((B j).map emb)) := by
      rw [card_pairs_union_left G hd, card_pairs_union_right G _ hd,
        card_pairs_union_right G _ hd, card_pairs_comm G ((B j).map emb) ((B i).map emb)]
      ring
    have ei : (#(pairs G ((B i).map emb) ((B i).map emb)) : ℝ) = pairsIn E (B i) := by
      rw [card_pairs_map_subtype]; unfold pairsIn; convert rfl
    have ej : (#(pairs G ((B j).map emb) ((B j).map emb)) : ℝ) = pairsIn E (B j) := by
      rw [card_pairs_map_subtype]; unfold pairsIn; convert rfl
    have hs' : (pairsIn E (B i ∪ B j) : ℝ) = pairsIn E (B i) + pairsIn E (B j) +
        2 * #(pairs G ((B i).map emb) ((B j).map emb)) := by
      rw [← hZ, ← ei, ← ej]; exact_mod_cast hsplit
    have hg3 := hgood3 i j hij
    push Not at hg3
    have hmu := mu_pairs_dev (K := K) (m := m) (c := 2) (by norm_num)
      (by
        by_contra h; push Not at h
        have : K = 1 := by omega
        subst this; exact hij (Subsingleton.elim i j))
      (by rw [← hUm]; omega) hE0
    have hμ2 : μ (2 * m) = ((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) - 1) /
        (((K * m : ℕ) : ℝ) * (((K * m : ℕ) : ℝ) - 1)) * #E := by
      simp only [μ, hNWe]
    rw [← hμ2] at hmu
    have hd2 := hdevc 2 le_rfl
    have hZdev : |(pairsIn E (B i ∪ B j) : ℝ) - 4 * #E / (K : ℝ) ^ 2| ≤
        ε₂ * M / (4 * (K : ℝ) ^ 2) + ε₂ * M / (4 * (K : ℝ) ^ 2) := by
      have e4 : (4 : ℝ) * #E / (K : ℝ) ^ 2 = ((2 : ℕ) : ℝ) ^ 2 * #E / (K : ℝ) ^ 2 := by
        push_cast; ring
      rw [e4]
      calc |(pairsIn E (B i ∪ B j) : ℝ) - ((2 : ℕ) : ℝ) ^ 2 * #E / (K : ℝ) ^ 2|
          ≤ |(pairsIn E (B i ∪ B j) : ℝ) - μ (2 * m)| +
            |μ (2 * m) - ((2 : ℕ) : ℝ) ^ 2 * #E / (K : ℝ) ^ 2| := abs_sub_le _ _ _
        _ ≤ ε₂ * M / (4 * (K : ℝ) ^ 2) + ε₂ * M / (4 * (K : ℝ) ^ 2) :=
            add_le_add (le_of_lt (by rw [← ht₃]; exact hg3)) (hmu.trans hd2)
    have hi := hsingle i
    have hj := hsingle j
    rw [hEU]
    set X := (#(pairs G ((B i).map emb) ((B j).map emb)) : ℝ)
    have hX : X = ((pairsIn E (B i ∪ B j) : ℝ) - pairsIn E (B i) - pairsIn E (B j)) / 2 := by
      rw [hs']; ring
    rw [hX]
    rw [abs_le] at hZdev hi hj ⊢
    have hq : ε₂ * M / (4 * (K : ℝ) ^ 2) = ε₂ * M / (K : ℝ) ^ 2 / 4 := by ring
    have hq0 : 0 ≤ ε₂ * M / (K : ℝ) ^ 2 := by positivity
    rw [hq] at hZdev hi hj
    have e5 : (4 : ℝ) * #E / (K : ℝ) ^ 2 = 4 * (#E / (K : ℝ) ^ 2) := by ring
    rw [e5] at hZdev
    constructor <;> linarith [hZdev.1, hZdev.2, hi.1, hi.2, hj.1, hj.2]

end CKLOT
