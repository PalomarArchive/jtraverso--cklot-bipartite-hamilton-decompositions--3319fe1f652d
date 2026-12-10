/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipPartition431
public import CKLOTTwoCliques.TwoCliques.Slices

/-!
# Lemma 4.3.2: localized slices

For one side `(X₀, X₁, …, X_K)` of a `(K, m, ε, ε₁, ε₂)`-partition we label every edge of
`G[X₀ ∪ X]` (`X = X₁ ∪ ⋯ ∪ X_K`) by a pair `(i, j) ∈ [K]²` (`bipLab`); the localized slice
`H_{ij}` is `bipSlice G X' σ i j`, the edges of `G[X']` with label `(i, j)`. As in the memoir:

* the `X₀X_i`-edges are split into `K` parts by a random partition with control of every star
  at `x ∈ X₀` (`exists_split_pairs` of the two-cliques case, Chebyshev); part `j` goes to `H_{ij}`;
* the edges inside `X_i` go to `H_{ii}`;
* the `X_iX_j`-edges (`i < j`) are split into two halves (`H_{ij}` and `H_{ji}`);
* the edges inside `X₀` are distributed equally among the `K²` slices.

`IsLocSlices` records (i)–(vi) of the memoir, with edge numbers written as numbers of ordered
pairs (`2e(·)` for edges inside a set), which gives the memoir's bounds in an equivalent or
slightly stronger form. (i) is stated in the stronger form noted after the memoir's proof
(the `X₀`-edges of `H_{ij}` go to `X_i` only).

`lemma_4_3_2`: every `(K, m, ε, ε₁, ε₂)`-partition with `8K⁴ε ≤ ε₁²`, `K²ε ≤ ε₁` and `n ≥ N₀`
has localized slices on both sides (the bi-framework hypothesis of the memoir is not needed).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore OverfullWork.UniformSubsetSampling

set_option linter.unusedSectionVars false

universe u

/-! ### Balanced labellings -/

/-- A finite set can be labelled by `I` with every label used at least `⌊|E| / |I|⌋` times. -/
theorem exists_low_labelling {α I : Type*} [DecidableEq α] [Fintype I] [DecidableEq I]
    [Nonempty I] (E : Finset α) :
    ∃ f : α → I, ∀ j, #E / Fintype.card I ≤ #(E.filter fun p => f p = j) := by
  classical
  have hI : 0 < Fintype.card I := Fintype.card_pos
  obtain ⟨size, hsum, hsz⟩ := exists_balanced_sizes hI (Fintype.card E)
  obtain ⟨rank, hrank⟩ := exists_partition_avoiding size hsum (fun _ _ => False)
    (by simp [probability])
  let f : α → I := fun x => if h : x ∈ E then rank ⟨x, h⟩ else Classical.arbitrary I
  have hf : ∀ q : E, f q.1 = rank q := fun q => by simp [f, q.2]
  refine ⟨f, fun j => ?_⟩
  have hc : #(E.filter fun p => f p = j) = #(slice rank j) := by
    refine (card_bij (fun q _ => q.1) (fun q hq => ?_) (fun q _ q' _ h => Subtype.ext h)
      (fun p hp => ?_)).symm
    · simp only [mem_slice] at hq
      simp only [mem_filter]
      exact ⟨q.2, (hf q).trans hq⟩
    · simp only [mem_filter] at hp
      refine ⟨⟨p, hp.1⟩, ?_, rfl⟩
      simp only [mem_slice]
      rw [← hf ⟨p, hp.1⟩]
      exact hp.2
  rw [hc, (hrank j).1, ← Fintype.card_coe E]
  exact (hsz j).1

/-- If every label is used at least `⌊|E| / c⌋` times, then every label is used
`|E| / c ± c` times. -/
theorem abs_card_filter_sub_le {α I : Type*} [DecidableEq α] [Fintype I] [DecidableEq I]
    (E : Finset α) (f : α → I) (hI : 0 < Fintype.card I)
    (hlow : ∀ j, #E / Fintype.card I ≤ #(E.filter fun p => f p = j)) (j : I) :
    |(#(E.filter fun p => f p = j) : ℝ) - #E / Fintype.card I| ≤ Fintype.card I := by
  have hcR : (0 : ℝ) < Fintype.card I := by exact_mod_cast hI
  have hc1 : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast hI
  have hq := le_nat_div_add_one_mul (N := #E) hI
  have hq' : (#E : ℝ) / Fintype.card I - 1 ≤ ((#E / Fintype.card I : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hcR]; linarith
  have hlowR : ∀ j', ((#E / Fintype.card I : ℕ) : ℝ) ≤ #(E.filter fun p => f p = j') :=
    fun j' => by exact_mod_cast hlow j'
  have hsum : #E = ∑ j' ∈ (univ : Finset I), #(E.filter fun p => f p = j') :=
    card_eq_sum_card_fiberwise (fun x _ => mem_univ (f x))
  have hsumR : (#E : ℝ) = #(E.filter fun p => f p = j) +
      ∑ j' ∈ univ.erase j, (#(E.filter fun p => f p = j') : ℝ) := by
    rw [hsum]; push_cast; rw [← add_sum_erase _ _ (mem_univ j)]
  have hrest : ((Fintype.card I : ℝ) - 1) * ((#E / Fintype.card I : ℕ) : ℝ) ≤
      ∑ j' ∈ univ.erase j, (#(E.filter fun p => f p = j') : ℝ) := by
    calc ((Fintype.card I : ℝ) - 1) * ((#E / Fintype.card I : ℕ) : ℝ)
        = ∑ _j' ∈ univ.erase j, ((#E / Fintype.card I : ℕ) : ℝ) := by
          rw [sum_const, card_erase_of_mem (mem_univ j), card_univ, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ Fintype.card I), Nat.cast_one]
      _ ≤ _ := sum_le_sum fun j' _ => hlowR j'
  have h1 : ((Fintype.card I : ℝ) - 1) * ((#E : ℝ) / Fintype.card I - 1) ≤
      ((Fintype.card I : ℝ) - 1) * ((#E / Fintype.card I : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hq' (by linarith)
  have hmul : (Fintype.card I : ℝ) * ((#E : ℝ) / Fintype.card I) = #E :=
    mul_div_cancel₀ _ hcR.ne'
  have e : (#E : ℝ) - ((Fintype.card I : ℝ) - 1) * ((#E : ℝ) / Fintype.card I - 1) =
      (#E : ℝ) / Fintype.card I + Fintype.card I - 1 := by
    linear_combination (-1 : ℝ) * hmul
  rw [abs_le]
  constructor
  · have := hlowR j; linarith
  · linarith

/-- Two-step error propagation. -/
theorem abs_two_step {x N e M k c : ℝ} (hk : 0 < k) (h1 : |x - N / k| ≤ c)
    (h2 : |N - e / k| ≤ M / k) : |x - e / k ^ 2| ≤ c + M / k ^ 2 := by
  have e1 : x - e / k ^ 2 = (x - N / k) + (N - e / k) / k := by field_simp; ring
  have h3 : |(N - e / k) / k| ≤ M / k ^ 2 := by
    rw [abs_div, abs_of_pos hk, show M / k ^ 2 = M / k / k by rw [div_div, ← sq]]
    exact div_le_div_of_nonneg_right h2 hk.le
  rw [e1]
  calc |(x - N / k) + (N - e / k) / k| ≤ |x - N / k| + |(N - e / k) / k| := abs_add_le _ _
    _ ≤ c + M / k ^ 2 := add_le_add h1 h3

/-! ### A linear order on the vertices and edges inside a set -/

section Order

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The position of `v` in a fixed enumeration of `V`. -/
noncomputable def bipOrd (v : V) : ℕ := (Fintype.equivFin V v : ℕ)

theorem bipOrd_inj : Function.Injective (bipOrd (V := V)) := fun _ _ h =>
  (Fintype.equivFin V).injective (Fin.ext h)

/-- Every edge inside `S` is counted twice by `pairs`. -/
theorem card_pairs_self_two (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) :
    #(pairs H S S) = 2 * #((pairs H S S).filter fun p => bipOrd p.1 < bipOrd p.2) := by
  have h := card_filter_add_card_filter_not (s := pairs H S S)
    (fun p : V × V => bipOrd p.1 < bipOrd p.2)
  have hsw : #((pairs H S S).filter fun p => ¬ bipOrd p.1 < bipOrd p.2) =
      #((pairs H S S).filter fun p => bipOrd p.1 < bipOrd p.2) := by
    refine card_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun p _ q _ h => ?_)
      (fun q hq => ?_)
    · simp only [pairs, mem_filter, mem_univ, true_and] at hp ⊢
      refine ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, ?_⟩
      have hne : bipOrd p.1 ≠ bipOrd p.2 := fun e => H.ne_of_adj hp.1.2.2 (bipOrd_inj e)
      omega
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · simp only [pairs, mem_filter, mem_univ, true_and] at hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [pairs, mem_filter, mem_univ, true_and]
      exact ⟨⟨hq.1.2.1, hq.1.1, hq.1.2.2.symm⟩, by omega⟩
  omega

end Order

/-! ### Slices of a labelling -/

section SliceGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}

/-- The slice `(i, j)` of a labelling `σ` of the edges of `G[S]`. -/
def bipSlice (G : SimpleGraph V) (S : Finset V) (σ : V → V → Fin K × Fin K) (i j : Fin K) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ S ∧ v ∈ S ∧ σ u v = (i, j) ∧ σ v u = (i, j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (σ : V → V → Fin K × Fin K)
    (i j : Fin K) : DecidableRel (bipSlice G S σ i j).Adj := fun u v =>
  decidable_of_iff (G.Adj u v ∧ u ∈ S ∧ v ∈ S ∧ σ u v = (i, j) ∧ σ v u = (i, j)) Iff.rfl

omit [Fintype V] in
@[simp] theorem bipSlice_adj {G : SimpleGraph V} {S : Finset V} {σ : V → V → Fin K × Fin K}
    {i j : Fin K} {u v : V} :
    (bipSlice G S σ i j).Adj u v ↔
      G.Adj u v ∧ u ∈ S ∧ v ∈ S ∧ σ u v = (i, j) ∧ σ v u = (i, j) :=
  Iff.rfl

/-- All neighbours in a slice lie in `S`, so the degree is the number of neighbours in `S`. -/
theorem degree_bipSlice (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (σ : V → V → Fin K × Fin K) (i j : Fin K) (v : V) :
    (bipSlice G S σ i j).degree v = neighboursIn (bipSlice G S σ i j) S v := by
  unfold neighboursIn
  rw [filter_true_of_mem fun w hw =>
      (((bipSlice G S σ i j).mem_neighborFinset v w).mp hw).2.2.1,
    SimpleGraph.card_neighborFinset_eq_degree]

end SliceGraph

/-! ### The labelling -/

section Labels

variable {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ} (X₀ : Finset V)
  (Xcl : Fin K → Finset V) (d0 : Fin K) (κ : V × V → Fin K × Fin K) (ρ : Fin K → V × V → Fin K)
  (τ : Fin K → Fin K → V × V → Fin 2)

/-- The slice label of the pair `uv`: `κ` inside `X₀` (on the pair oriented by `bipOrd`),
`(i, ρ_i)` between `X₀` and `X_i`, `(i, i)` inside `X_i`, and `(i, j)` or `(j, i)` (by `τ_{ij}` on
the pair oriented from `X_i` to `X_j`, `i < j`) between `X_i` and `X_j`. -/
noncomputable def bipLab (u v : V) : Fin K × Fin K :=
  if u ∈ X₀ then
    (if v ∈ X₀ then (if bipOrd u < bipOrd v then κ (u, v) else κ (v, u))
     else (clIdx Xcl d0 v, ρ (clIdx Xcl d0 v) (u, v)))
  else if v ∈ X₀ then (clIdx Xcl d0 u, ρ (clIdx Xcl d0 u) (v, u))
  else if clIdx Xcl d0 u = clIdx Xcl d0 v then (clIdx Xcl d0 u, clIdx Xcl d0 u)
  else if clIdx Xcl d0 u < clIdx Xcl d0 v then
    (if τ (clIdx Xcl d0 u) (clIdx Xcl d0 v) (u, v) = 0 then (clIdx Xcl d0 u, clIdx Xcl d0 v)
     else (clIdx Xcl d0 v, clIdx Xcl d0 u))
  else
    (if τ (clIdx Xcl d0 v) (clIdx Xcl d0 u) (v, u) = 0 then (clIdx Xcl d0 v, clIdx Xcl d0 u)
     else (clIdx Xcl d0 u, clIdx Xcl d0 v))

variable {X₀ Xcl}

theorem bipLab_00 {u v : V} (hu : u ∈ X₀) (hv : v ∈ X₀) (h : bipOrd u < bipOrd v) :
    bipLab X₀ Xcl d0 κ ρ τ u v = κ (u, v) := by
  unfold bipLab; rw [if_pos hu, if_pos hv, if_pos h]

theorem bipLab_00' {u v : V} (hu : u ∈ X₀) (hv : v ∈ X₀) (h : ¬ bipOrd u < bipOrd v) :
    bipLab X₀ Xcl d0 κ ρ τ u v = κ (v, u) := by
  unfold bipLab; rw [if_pos hu, if_pos hv, if_neg h]

theorem bipLab_0c (hX : ∀ i, Disjoint (Xcl i) X₀) (hd : Pairwise fun i j => Disjoint (Xcl i) (Xcl j))
    {u v : V} {a : Fin K} (hu : u ∈ X₀) (hv : v ∈ Xcl a) :
    bipLab X₀ Xcl d0 κ ρ τ u v = (a, ρ a (u, v)) := by
  have hv0 : v ∉ X₀ := disjoint_left.mp (hX a) hv
  unfold bipLab; rw [if_pos hu, if_neg hv0, clIdx_eq hd d0 hv]

theorem bipLab_c0 (hX : ∀ i, Disjoint (Xcl i) X₀) (hd : Pairwise fun i j => Disjoint (Xcl i) (Xcl j))
    {u v : V} {a : Fin K} (hu : u ∈ Xcl a) (hv : v ∈ X₀) :
    bipLab X₀ Xcl d0 κ ρ τ u v = (a, ρ a (v, u)) := by
  have hu0 : u ∉ X₀ := disjoint_left.mp (hX a) hu
  unfold bipLab; rw [if_neg hu0, if_pos hv, clIdx_eq hd d0 hu]

theorem bipLab_cc (hX : ∀ i, Disjoint (Xcl i) X₀) (hd : Pairwise fun i j => Disjoint (Xcl i) (Xcl j))
    {u v : V} {a b : Fin K} (hu : u ∈ Xcl a) (hv : v ∈ Xcl b) :
    bipLab X₀ Xcl d0 κ ρ τ u v =
      if a = b then (a, a) else if a < b then (if τ a b (u, v) = 0 then (a, b) else (b, a))
      else (if τ b a (v, u) = 0 then (b, a) else (a, b)) := by
  have hu0 : u ∉ X₀ := disjoint_left.mp (hX a) hu
  have hv0 : v ∉ X₀ := disjoint_left.mp (hX b) hv
  unfold bipLab; rw [if_neg hu0, if_neg hv0, clIdx_eq hd d0 hu, clIdx_eq hd d0 hv]

omit [DecidableEq V] in
theorem mem_exc_or_cl {v : V} [DecidableEq V] (hv : v ∈ X₀ ∪ clusterUnion Xcl) :
    v ∈ X₀ ∨ ∃ a, v ∈ Xcl a := by
  rcases mem_union.mp hv with h | h
  · exact Or.inl h
  · exact Or.inr (mem_clusterUnion.mp h)

theorem bipLab_symm (hX : ∀ i, Disjoint (Xcl i) X₀)
    (hd : Pairwise fun i j => Disjoint (Xcl i) (Xcl j)) {u v : V}
    (hu : u ∈ X₀ ∪ clusterUnion Xcl) (hv : v ∈ X₀ ∪ clusterUnion Xcl) :
    bipLab X₀ Xcl d0 κ ρ τ u v = bipLab X₀ Xcl d0 κ ρ τ v u := by
  rcases mem_exc_or_cl hu with hu | ⟨a, hu⟩ <;> rcases mem_exc_or_cl hv with hv | ⟨b, hv⟩
  · by_cases h : bipOrd u < bipOrd v
    · rw [bipLab_00 d0 κ ρ τ hu hv h, bipLab_00' d0 κ ρ τ hv hu (not_lt.mpr h.le)]
    · by_cases h' : bipOrd v < bipOrd u
      · rw [bipLab_00' d0 κ ρ τ hu hv h, bipLab_00 d0 κ ρ τ hv hu h']
      · have := bipOrd_inj (le_antisymm (not_lt.mp h') (not_lt.mp h))
        subst this; rfl
  · rw [bipLab_0c d0 κ ρ τ hX hd hu hv, bipLab_c0 d0 κ ρ τ hX hd hv hu]
  · rw [bipLab_c0 d0 κ ρ τ hX hd hu hv, bipLab_0c d0 κ ρ τ hX hd hv hu]
  · rw [bipLab_cc d0 κ ρ τ hX hd hu hv, bipLab_cc d0 κ ρ τ hX hd hv hu]
    rcases lt_trichotomy a b with h | rfl | h
    · simp only [if_neg h.ne, if_pos h, if_neg h.ne', if_neg (not_lt.mpr h.le)]
    · simp
    · simp only [if_neg h.ne', if_pos h, if_neg h.ne, if_neg (not_lt.mpr h.le)]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- (i): the edges of `H_{ij}` lie in `G[X₀] ∪ G[X₀, X_i] ∪ G[X_i, X_j]`. -/
theorem bipSlice_loc (hX : ∀ i, Disjoint (Xcl i) X₀)
    (hd : Pairwise fun i j => Disjoint (Xcl i) (Xcl j)) {i j : Fin K} {u v : V}
    (h : (bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) i j).Adj u v) :
    G.Adj u v ∧ ((u ∈ X₀ ∧ v ∈ X₀) ∨ (u ∈ X₀ ∧ v ∈ Xcl i) ∨ (u ∈ Xcl i ∧ v ∈ X₀) ∨
      (u ∈ Xcl i ∧ v ∈ Xcl j) ∨ (u ∈ Xcl j ∧ v ∈ Xcl i)) := by
  obtain ⟨hadj, hu, hv, hl, -⟩ := h
  refine ⟨hadj, ?_⟩
  rcases mem_exc_or_cl hu with hu | ⟨a, hu⟩ <;> rcases mem_exc_or_cl hv with hv | ⟨b, hv⟩
  · exact Or.inl ⟨hu, hv⟩
  · rw [bipLab_0c d0 κ ρ τ hX hd hu hv] at hl
    obtain ⟨rfl, -⟩ := Prod.mk.inj hl
    exact Or.inr (Or.inl ⟨hu, hv⟩)
  · rw [bipLab_c0 d0 κ ρ τ hX hd hu hv] at hl
    obtain ⟨rfl, -⟩ := Prod.mk.inj hl
    exact Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))
  · right; right; right
    rw [bipLab_cc d0 κ ρ τ hX hd hu hv] at hl
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl] at hl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
      exact Or.inl ⟨hu, hv⟩
    · rw [if_neg hab] at hl
      by_cases hlt : a < b
      · rw [if_pos hlt] at hl
        by_cases hτ : τ a b (u, v) = 0
        · rw [if_pos hτ] at hl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
          exact Or.inl ⟨hu, hv⟩
        · rw [if_neg hτ] at hl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
          exact Or.inr ⟨hu, hv⟩
      · rw [if_neg hlt] at hl
        by_cases hτ : τ b a (v, u) = 0
        · rw [if_pos hτ] at hl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
          exact Or.inr ⟨hu, hv⟩
        · rw [if_neg hτ] at hl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
          exact Or.inl ⟨hu, hv⟩

/-- The `X₀X`-pairs of `H_{ij}`: part `j` of the split of `E(X₀, X_i)`. -/
theorem pairs_slice_exc (hX : ∀ i, Disjoint (Xcl i) X₀)
    (hd : Pairwise fun i j => Disjoint (Xcl i) (Xcl j)) (i j : Fin K) :
    pairs (bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) i j) X₀
      (clusterUnion Xcl) = (pairs G X₀ (Xcl i)).filter fun p => ρ i p = j := by
  ext p
  simp only [pairs, mem_filter, mem_univ, true_and, bipSlice_adj]
  constructor
  · rintro ⟨h1, h2, hadj, -, -, hl, -⟩
    obtain ⟨a, ha⟩ := mem_clusterUnion.mp h2
    rw [bipLab_0c d0 κ ρ τ hX hd h1 ha, Prod.mk.eta] at hl
    obtain ⟨rfl, hj⟩ := Prod.mk.inj hl
    exact ⟨⟨h1, ha, hadj⟩, hj⟩
  · rintro ⟨⟨h1, h2, hadj⟩, hj⟩
    have hX2 : p.2 ∈ clusterUnion Xcl := mem_clusterUnion.mpr ⟨i, h2⟩
    refine ⟨h1, hX2, hadj, mem_union_left _ h1, mem_union_right _ hX2, ?_, ?_⟩
    · rw [bipLab_0c d0 κ ρ τ hX hd h1 h2, Prod.mk.eta, hj]
    · rw [bipLab_c0 d0 κ ρ τ hX hd h2 h1, Prod.mk.eta, hj]

/-- The `X₀X₀`-pairs of `H_{ij}` (oriented by `bipOrd`): the label class `(i, j)` of `κ`. -/
theorem pairs_slice_00 (i j : Fin K) :
    (pairs (bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) i j) X₀ X₀).filter
      (fun p => bipOrd p.1 < bipOrd p.2) =
      ((pairs G X₀ X₀).filter fun p => bipOrd p.1 < bipOrd p.2).filter fun p => κ p = (i, j) := by
  ext p
  simp only [pairs, mem_filter, mem_univ, true_and, bipSlice_adj]
  constructor
  · rintro ⟨⟨h1, h2, hadj, -, -, hl, -⟩, ho⟩
    rw [bipLab_00 d0 κ ρ τ h1 h2 ho, Prod.mk.eta] at hl
    exact ⟨⟨⟨h1, h2, hadj⟩, ho⟩, hl⟩
  · rintro ⟨⟨⟨h1, h2, hadj⟩, ho⟩, hl⟩
    refine ⟨⟨h1, h2, hadj, mem_union_left _ h1, mem_union_left _ h2, ?_, ?_⟩, ho⟩
    · rw [bipLab_00 d0 κ ρ τ h1 h2 ho, Prod.mk.eta, hl]
    · rw [bipLab_00' d0 κ ρ τ h2 h1 (not_lt.mpr ho.le), Prod.mk.eta, hl]

/-- The `XX`-pairs of `H_{ii}` are the pairs inside `X_i`. -/
theorem pairs_slice_diag (hX : ∀ i, Disjoint (Xcl i) X₀)
    (hd : Pairwise fun i j => Disjoint (Xcl i) (Xcl j)) (i : Fin K) :
    pairs (bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) i i) (clusterUnion Xcl)
      (clusterUnion Xcl) = pairs G (Xcl i) (Xcl i) := by
  ext p
  simp only [pairs, mem_filter, mem_univ, true_and, bipSlice_adj]
  constructor
  · rintro ⟨h1, h2, hadj, -, -, hl, -⟩
    obtain ⟨a, ha⟩ := mem_clusterUnion.mp h1
    obtain ⟨b, hb⟩ := mem_clusterUnion.mp h2
    rw [bipLab_cc d0 κ ρ τ hX hd ha hb] at hl
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl] at hl
      obtain ⟨rfl, -⟩ := Prod.mk.inj hl
      exact ⟨ha, hb, hadj⟩
    · exfalso
      rw [if_neg hab] at hl
      split_ifs at hl <;> simp only [Prod.mk.injEq] at hl <;> exact hab (by rw [hl.1, hl.2])
  · rintro ⟨h1, h2, hadj⟩
    have hX1 : p.1 ∈ clusterUnion Xcl := mem_clusterUnion.mpr ⟨i, h1⟩
    have hX2 : p.2 ∈ clusterUnion Xcl := mem_clusterUnion.mpr ⟨i, h2⟩
    refine ⟨hX1, hX2, hadj, mem_union_right _ hX1, mem_union_right _ hX2, ?_, ?_⟩
    · rw [bipLab_cc d0 κ ρ τ hX hd h1 h2, if_pos rfl]
    · rw [bipLab_cc d0 κ ρ τ hX hd h2 h1, if_pos rfl]

/-- For `i ≠ j`, the `XX`-pairs of `H_{ij}` go between `X_i` and `X_j`. -/
theorem pairs_slice_split (hX : ∀ i, Disjoint (Xcl i) X₀)
    (hd : Pairwise fun i j => Disjoint (Xcl i) (Xcl j)) {i j : Fin K} (hij : i ≠ j) :
    pairs (bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) i j) (clusterUnion Xcl)
      (clusterUnion Xcl) =
      pairs (bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) i j) (Xcl i) (Xcl j) ∪
      pairs (bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) i j) (Xcl j) (Xcl i) := by
  have hnX : ∀ {w : V}, w ∈ clusterUnion Xcl → w ∉ X₀ := fun hw h0 => by
    obtain ⟨a, ha⟩ := mem_clusterUnion.mp hw
    exact disjoint_left.mp (hX a) ha h0
  ext p
  simp only [mem_union, pairs, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, hA⟩
    rcases (bipSlice_loc d0 κ ρ τ G hX hd hA).2 with ⟨hu, -⟩ | ⟨hu, -⟩ | ⟨-, hv⟩ | ⟨hu, hv⟩ |
        ⟨hu, hv⟩
    · exact absurd hu (hnX h1)
    · exact absurd hu (hnX h1)
    · exact absurd hv (hnX h2)
    · exact Or.inl ⟨hu, hv, hA⟩
    · exact Or.inr ⟨hu, hv, hA⟩
  · rintro (⟨h1, h2, hA⟩ | ⟨h1, h2, hA⟩)
    · exact ⟨mem_clusterUnion.mpr ⟨i, h1⟩, mem_clusterUnion.mpr ⟨j, h2⟩, hA⟩
    · exact ⟨mem_clusterUnion.mpr ⟨j, h1⟩, mem_clusterUnion.mpr ⟨i, h2⟩, hA⟩

theorem fin2_eq_one {x : Fin 2} (h : x ≠ 0) : x = 1 := by
  revert x h; decide

/-- `a < b`: the `X_aX_b`-pairs of `H_{ab}` are the class `0` of `τ_{ab}`. -/
theorem pairs_slice_lt (hX : ∀ i, Disjoint (Xcl i) X₀)
    (hd : Pairwise fun i j => Disjoint (Xcl i) (Xcl j)) {a b : Fin K} (h : a < b) :
    pairs (bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) a b) (Xcl a) (Xcl b) =
      (pairs G (Xcl a) (Xcl b)).filter fun p => τ a b p = 0 := by
  ext p
  simp only [pairs, mem_filter, mem_univ, true_and, bipSlice_adj]
  constructor
  · rintro ⟨h1, h2, hadj, -, -, hl, -⟩
    rw [bipLab_cc d0 κ ρ τ hX hd h1 h2, if_neg h.ne, if_pos h, Prod.mk.eta] at hl
    refine ⟨⟨h1, h2, hadj⟩, ?_⟩
    by_contra hc
    rw [if_neg hc] at hl
    exact h.ne' (Prod.mk.inj hl).1
  · rintro ⟨⟨h1, h2, hadj⟩, hτ⟩
    have hX1 : p.1 ∈ clusterUnion Xcl := mem_clusterUnion.mpr ⟨a, h1⟩
    have hX2 : p.2 ∈ clusterUnion Xcl := mem_clusterUnion.mpr ⟨b, h2⟩
    refine ⟨h1, h2, hadj, mem_union_right _ hX1, mem_union_right _ hX2, ?_, ?_⟩
    · rw [bipLab_cc d0 κ ρ τ hX hd h1 h2, if_neg h.ne, if_pos h, Prod.mk.eta, if_pos hτ]
    · rw [bipLab_cc d0 κ ρ τ hX hd h2 h1, if_neg h.ne', if_neg (not_lt.mpr h.le), Prod.mk.eta,
        if_pos hτ]

/-- `a < b`: the `X_aX_b`-pairs of `H_{ba}` are the class `1` of `τ_{ab}`. -/
theorem pairs_slice_gt (hX : ∀ i, Disjoint (Xcl i) X₀)
    (hd : Pairwise fun i j => Disjoint (Xcl i) (Xcl j)) {a b : Fin K} (h : a < b) :
    pairs (bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) b a) (Xcl a) (Xcl b) =
      (pairs G (Xcl a) (Xcl b)).filter fun p => τ a b p = 1 := by
  ext p
  simp only [pairs, mem_filter, mem_univ, true_and, bipSlice_adj]
  constructor
  · rintro ⟨h1, h2, hadj, -, -, hl, -⟩
    rw [bipLab_cc d0 κ ρ τ hX hd h1 h2, if_neg h.ne, if_pos h, Prod.mk.eta] at hl
    refine ⟨⟨h1, h2, hadj⟩, ?_⟩
    by_cases hτ : τ a b p = 0
    · rw [if_pos hτ] at hl
      exact absurd (Prod.mk.inj hl).1 h.ne
    · exact fin2_eq_one hτ
  · rintro ⟨⟨h1, h2, hadj⟩, hτ⟩
    have hτ0 : τ a b p ≠ 0 := by rw [hτ]; decide
    have hX1 : p.1 ∈ clusterUnion Xcl := mem_clusterUnion.mpr ⟨a, h1⟩
    have hX2 : p.2 ∈ clusterUnion Xcl := mem_clusterUnion.mpr ⟨b, h2⟩
    refine ⟨h1, h2, hadj, mem_union_right _ hX1, mem_union_right _ hX2, ?_, ?_⟩
    · rw [bipLab_cc d0 κ ρ τ hX hd h1 h2, if_neg h.ne, if_pos h, Prod.mk.eta, if_neg hτ0]
    · rw [bipLab_cc d0 κ ρ τ hX hd h2 h1, if_neg h.ne', if_neg (not_lt.mpr h.le), Prod.mk.eta,
        if_neg hτ0]

/-- For `i ≠ j`, `H_{ij}` has half of the `X_iX_j`-edges, up to `2`. -/
theorem card_slice_inner_ne (hX : ∀ i, Disjoint (Xcl i) X₀)
    (hd : Pairwise fun i j => Disjoint (Xcl i) (Xcl j))
    (hτ : ∀ a b : Fin K, ∀ s, #(pairs G (Xcl a) (Xcl b)) / Fintype.card (Fin 2) ≤
      #((pairs G (Xcl a) (Xcl b)).filter fun p => τ a b p = s)) {i j : Fin K} (hij : i ≠ j) :
    |(#(pairs (bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) i j)
      (clusterUnion Xcl) (clusterUnion Xcl)) : ℝ) - #(pairs G (Xcl i) (Xcl j))| ≤ 4 := by
  have hsplit := pairs_slice_split d0 κ ρ τ G hX hd hij
  have hdis : Disjoint
      (pairs (bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) i j) (Xcl i) (Xcl j))
      (pairs (bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) i j) (Xcl j) (Xcl i)) :=
    disjoint_left.mpr fun p hp hq =>
      disjoint_left.mp (hd hij) (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1
  have hc2 : #(pairs (bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) i j)
      (clusterUnion Xcl) (clusterUnion Xcl)) =
      2 * #(pairs (bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) i j)
        (Xcl i) (Xcl j)) := by
    rw [hsplit, card_union_of_disjoint hdis,
      card_pairs_comm (bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) i j)
        (Xcl j) (Xcl i)]
    ring
  have hx : |(#(pairs (bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) i j)
      (Xcl i) (Xcl j)) : ℝ) - #(pairs G (Xcl i) (Xcl j)) / 2| ≤ 2 := by
    rcases lt_or_gt_of_ne hij with h | h
    · rw [pairs_slice_lt d0 κ ρ τ G hX hd h]
      simpa using abs_card_filter_sub_le (pairs G (Xcl i) (Xcl j)) (τ i j) Fintype.card_pos
        (hτ i j) 0
    · rw [card_pairs_comm (bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) i j)
        (Xcl i) (Xcl j), pairs_slice_gt d0 κ ρ τ G hX hd h, card_pairs_comm G (Xcl i) (Xcl j)]
      simpa using abs_card_filter_sub_le (pairs G (Xcl j) (Xcl i)) (τ j i) Fintype.card_pos
        (hτ j i) 1
  rw [hc2]
  push_cast
  rw [abs_le] at hx ⊢
  constructor <;> linarith [hx.1, hx.2]

end Labels

/-! ### Lemma 4.3.2 -/

section Lemma432

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- (i)–(vi) of Lemma 4.3.2 for one side `(X₀, X₁, …, X_K)`, `X' = X₀ ∪ X`, with
`H_{ij} = bipSlice G X' σ i j`. Edge numbers are numbers of ordered pairs. -/
structure IsLocSlices (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (ε₁ ε₂ : ℝ)
    (X₀ : Finset V) (Xcl : Fin K → Finset V) (σ : V → V → Fin K × Fin K) : Prop where
  /-- (i), in the stronger form: `X₀`-edges of `H_{ij}` go to `X₀ ∪ X_i`. -/
  loc : ∀ i j u v, (bipSlice G (X₀ ∪ clusterUnion Xcl) σ i j).Adj u v →
    G.Adj u v ∧ ((u ∈ X₀ ∧ v ∈ X₀) ∨ (u ∈ X₀ ∧ v ∈ Xcl i) ∨ (u ∈ Xcl i ∧ v ∈ X₀) ∨
      (u ∈ Xcl i ∧ v ∈ Xcl j) ∨ (u ∈ Xcl j ∧ v ∈ Xcl i))
  /-- (ii): every edge of `G[X']` lies in some slice … -/
  cover : ∀ u v, G.Adj u v → u ∈ X₀ ∪ clusterUnion Xcl → v ∈ X₀ ∪ clusterUnion Xcl →
    ∃ i j, (bipSlice G (X₀ ∪ clusterUnion Xcl) σ i j).Adj u v
  /-- … and in only one. -/
  unique : ∀ i j k l u v, (bipSlice G (X₀ ∪ clusterUnion Xcl) σ i j).Adj u v →
    (bipSlice G (X₀ ∪ clusterUnion Xcl) σ k l).Adj u v → i = k ∧ j = l
  /-- (iii) `2e(H_{ij}) = (2e(X') ± 9ε₂ max{n, 2e(X')}) / K²`. -/
  card : ∀ i j, |(#(pairs (bipSlice G (X₀ ∪ clusterUnion Xcl) σ i j) (X₀ ∪ clusterUnion Xcl)
      (X₀ ∪ clusterUnion Xcl)) : ℝ) -
      #(pairs G (X₀ ∪ clusterUnion Xcl) (X₀ ∪ clusterUnion Xcl)) / (K : ℝ) ^ 2| ≤
    9 * ε₂ * max (Fintype.card V : ℝ)
      (#(pairs G (X₀ ∪ clusterUnion Xcl) (X₀ ∪ clusterUnion Xcl))) / (K : ℝ) ^ 2
  /-- (iv) `e_{H_{ij}}(X₀, X) = (e(X₀, X) ± 2ε₂ max{n, e(X₀, X)}) / K²`. -/
  exc : ∀ i j, |(#(pairs (bipSlice G (X₀ ∪ clusterUnion Xcl) σ i j) X₀ (clusterUnion Xcl)) : ℝ) -
      #(pairs G X₀ (clusterUnion Xcl)) / (K : ℝ) ^ 2| ≤
    2 * ε₂ * max (Fintype.card V : ℝ) (#(pairs G X₀ (clusterUnion Xcl))) / (K : ℝ) ^ 2
  /-- (v) `2e_{H_{ij}}(X) = (2e(X) ± 2ε₂ max{n, 2e(X)}) / K²`. -/
  inner : ∀ i j, |(#(pairs (bipSlice G (X₀ ∪ clusterUnion Xcl) σ i j) (clusterUnion Xcl)
      (clusterUnion Xcl)) : ℝ) - #(pairs G (clusterUnion Xcl) (clusterUnion Xcl)) / (K : ℝ) ^ 2| ≤
    2 * ε₂ * max (Fintype.card V : ℝ) (#(pairs G (clusterUnion Xcl) (clusterUnion Xcl))) /
      (K : ℝ) ^ 2
  /-- (vi) `d_{H_{ij}}(v) = (d(v, X) ± 4ε₁n) / K²` for `v ∈ X₀` (see `degree_bipSlice`). -/
  deg : ∀ i j, ∀ v ∈ X₀, |(neighboursIn (bipSlice G (X₀ ∪ clusterUnion Xcl) σ i j)
      (X₀ ∪ clusterUnion Xcl) v : ℝ) - neighboursIn G (clusterUnion Xcl) v / (K : ℝ) ^ 2| ≤
    4 * ε₁ * Fintype.card V / (K : ℝ) ^ 2

/-- **Lemma 4.3.2, one side.** -/
theorem exists_side_slices (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ} (hK : 0 < K)
    {ε ε₁ ε₂ : ℝ} (X₀ : Finset V) (Xcl : Fin K → Finset V)
    (hd : Pairwise fun i j => Disjoint (Xcl i) (Xcl j)) (hX : ∀ i, Disjoint (Xcl i) X₀)
    (hcard : (#X₀ : ℝ) ≤ ε * Fintype.card V)
    (hP2 : ∀ v ∈ X₀, ∀ i, |(neighboursIn G (Xcl i) v : ℝ) -
      neighboursIn G (clusterUnion Xcl) v / K| ≤ ε₁ * Fintype.card V / K)
    (hP3 : ∀ i j, i ≠ j → |(#(pairs G (Xcl i) (Xcl j)) : ℝ) -
      #(pairs G (clusterUnion Xcl) (clusterUnion Xcl)) / (K : ℝ) ^ 2| ≤
      ε₂ * max (Fintype.card V : ℝ) (#(pairs G (clusterUnion Xcl) (clusterUnion Xcl))) /
        (K : ℝ) ^ 2)
    (hP4 : ∀ i, |(#(pairs G (Xcl i) (Xcl i)) : ℝ) -
      #(pairs G (clusterUnion Xcl) (clusterUnion Xcl)) / (K : ℝ) ^ 2| ≤
      ε₂ * max (Fintype.card V : ℝ) (#(pairs G (clusterUnion Xcl) (clusterUnion Xcl))) /
        (K : ℝ) ^ 2)
    (hP5 : ∀ i, |(#(pairs G (Xcl i) X₀) : ℝ) - #(pairs G (clusterUnion Xcl) X₀) / K| ≤
      ε₂ * max (Fintype.card V : ℝ) (#(pairs G (clusterUnion Xcl) X₀)) / K)
    (hε₂ : 0 ≤ ε₂) (hn₂ : 4 * (K : ℝ) ^ 4 ≤ ε₂ * Fintype.card V)
    (hn₁ : 4 * (K : ℝ) ^ 2 ≤ ε₁ * Fintype.card V) (hε : 8 * (K : ℝ) ^ 4 * ε ≤ ε₁ ^ 2)
    (hεK : (K : ℝ) ^ 2 * ε ≤ ε₁) :
    ∃ σ : V → V → Fin K × Fin K, IsLocSlices G K ε₁ ε₂ X₀ Xcl σ := by
  have d0 : Fin K := ⟨0, hK⟩
  have : Nonempty (Fin K) := ⟨d0⟩
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hdX : Disjoint X₀ (clusterUnion Xcl) := disjoint_left.mpr fun v hv hvX => by
    obtain ⟨a, ha⟩ := mem_clusterUnion.mp hvX
    exact disjoint_left.mp (hX a) ha hv
  -- numerics
  have hbig : ∀ M : ℝ, (Fintype.card V : ℝ) ≤ M → 4 * (K : ℝ) ^ 2 ≤ ε₂ * M / (K : ℝ) ^ 2 := by
    intro M hM
    rw [le_div_iff₀ hK2]
    calc 4 * (K : ℝ) ^ 2 * (K : ℝ) ^ 2 = 4 * (K : ℝ) ^ 4 := by ring
      _ ≤ ε₂ * Fintype.card V := hn₂
      _ ≤ ε₂ * M := mul_le_mul_of_nonneg_left hM hε₂
  set t : ℝ := ε₁ * Fintype.card V / (2 * (K : ℝ) ^ 2) with ht_def
  have ht2 : 2 ≤ t := by
    rw [ht_def, le_div_iff₀ (by positivity)]; linarith
  have ht1 : 1 < t := by linarith
  have htK : t + 1 ≤ ε₁ * Fintype.card V / (K : ℝ) ^ 2 := by
    have : ε₁ * Fintype.card V / (K : ℝ) ^ 2 = 2 * t := by rw [ht_def]; field_simp
    rw [this]; linarith
  have hcheb : (#X₀ : ℝ) * Fintype.card V < t ^ 2 := by
    have hε' : ε ≤ ε₁ ^ 2 / (8 * (K : ℝ) ^ 4) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : ε * Fintype.card V * Fintype.card V ≤ t ^ 2 / 2 := by
      have e : t ^ 2 / 2 = ε₁ ^ 2 / (8 * (K : ℝ) ^ 4) *
          ((Fintype.card V : ℝ) * Fintype.card V) := by
        rw [ht_def]; field_simp; ring
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_right hε' (by positivity)
    have h3 : 0 < t ^ 2 := by positivity
    calc (#X₀ : ℝ) * Fintype.card V ≤ ε * Fintype.card V * Fintype.card V :=
          mul_le_mul_of_nonneg_right hcard hn0
      _ ≤ t ^ 2 / 2 := h2
      _ < t ^ 2 := by linarith
  -- the random choices
  obtain ⟨κ, hκ⟩ := exists_low_labelling (I := Fin K × Fin K)
    ((pairs G X₀ X₀).filter fun p => bipOrd p.1 < bipOrd p.2)
  have hρ : ∀ i : Fin K, ∃ ρ : V × V → Fin K,
      (∀ j, #(pairs G X₀ (Xcl i)) / Fintype.card (Fin K) ≤
        #((pairs G X₀ (Xcl i)).filter fun p => ρ p = j)) ∧
      ∀ x ∈ X₀, ∀ j, |(#((G.neighborFinset x).filter fun w => w ∈ Xcl i ∧ ρ (x, w) = j) : ℝ) -
        neighboursIn G (Xcl i) x / K| < t + 1 := fun i => by
    obtain ⟨ρ, h1, h2⟩ := exists_split_pairs G X₀ (Xcl i) d0 ht1 hcheb
    exact ⟨ρ, h1, by simpa using h2⟩
  choose ρ hρ1 hρ2 using hρ
  have hτ : ∀ a b : Fin K, ∃ f : V × V → Fin 2, ∀ s, #(pairs G (Xcl a) (Xcl b)) /
      Fintype.card (Fin 2) ≤ #((pairs G (Xcl a) (Xcl b)).filter fun p => f p = s) :=
    fun a b => exists_low_labelling (I := Fin 2) (pairs G (Xcl a) (Xcl b))
  choose τ hτ using hτ
  -- the slices
  have hloc := fun i j u v (h : (bipSlice G (X₀ ∪ clusterUnion Xcl)
      (bipLab X₀ Xcl d0 κ ρ τ) i j).Adj u v) => bipSlice_loc d0 κ ρ τ G hX hd h
  -- (iv)
  have hexc : ∀ i j, |(#(pairs (bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) i j)
      X₀ (clusterUnion Xcl)) : ℝ) - #(pairs G X₀ (clusterUnion Xcl)) / (K : ℝ) ^ 2| ≤
      2 * ε₂ * max (Fintype.card V : ℝ) (#(pairs G X₀ (clusterUnion Xcl))) / (K : ℝ) ^ 2 := by
    intro i j
    rw [pairs_slice_exc d0 κ ρ τ G hX hd i j]
    have h1 := abs_card_filter_sub_le (pairs G X₀ (Xcl i)) (ρ i) Fintype.card_pos (hρ1 i) j
    simp only [Fintype.card_fin] at h1
    have h2 := hP5 i
    rw [card_pairs_comm G (Xcl i) X₀, card_pairs_comm G (clusterUnion Xcl) X₀] at h2
    have h3 := abs_two_step hKR h1 h2
    have h4 := hbig _ (le_max_left (Fintype.card V : ℝ) (#(pairs G X₀ (clusterUnion Xcl))))
    have h5 : (K : ℝ) ≤ 4 * (K : ℝ) ^ 2 := by nlinarith
    have e : 2 * ε₂ * max (Fintype.card V : ℝ) (#(pairs G X₀ (clusterUnion Xcl))) / (K : ℝ) ^ 2 =
        ε₂ * max (Fintype.card V : ℝ) (#(pairs G X₀ (clusterUnion Xcl))) / (K : ℝ) ^ 2 +
        ε₂ * max (Fintype.card V : ℝ) (#(pairs G X₀ (clusterUnion Xcl))) / (K : ℝ) ^ 2 := by ring
    rw [e]; linarith
  -- (v)
  have hinn : ∀ i j, |(#(pairs (bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) i j)
      (clusterUnion Xcl) (clusterUnion Xcl)) : ℝ) -
      #(pairs G (clusterUnion Xcl) (clusterUnion Xcl)) / (K : ℝ) ^ 2| ≤
      2 * ε₂ * max (Fintype.card V : ℝ) (#(pairs G (clusterUnion Xcl) (clusterUnion Xcl))) /
        (K : ℝ) ^ 2 := by
    intro i j
    have hM0 : 0 ≤ ε₂ * max (Fintype.card V : ℝ)
        (#(pairs G (clusterUnion Xcl) (clusterUnion Xcl))) / (K : ℝ) ^ 2 :=
      div_nonneg (mul_nonneg hε₂ (le_trans hn0 (le_max_left _ _))) hK2.le
    have e : 2 * ε₂ * max (Fintype.card V : ℝ) (#(pairs G (clusterUnion Xcl) (clusterUnion Xcl))) /
        (K : ℝ) ^ 2 = ε₂ * max (Fintype.card V : ℝ)
          (#(pairs G (clusterUnion Xcl) (clusterUnion Xcl))) / (K : ℝ) ^ 2 +
        ε₂ * max (Fintype.card V : ℝ) (#(pairs G (clusterUnion Xcl) (clusterUnion Xcl))) /
          (K : ℝ) ^ 2 := by ring
    by_cases hij : i = j
    · subst hij
      rw [pairs_slice_diag d0 κ ρ τ G hX hd i, e]
      have := hP4 i
      linarith
    · have h1 := card_slice_inner_ne d0 κ ρ τ G hX hd hτ hij
      have h3 := hP3 i j hij
      have h4 := hbig _ (le_max_left (Fintype.card V : ℝ)
        (#(pairs G (clusterUnion Xcl) (clusterUnion Xcl))))
      have hK4 : (4 : ℝ) ≤ 4 * (K : ℝ) ^ 2 := by nlinarith
      rw [e]
      rw [abs_le] at h1 h3 ⊢
      constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
  -- `X₀X₀`
  have h00 : ∀ i j, |(#(pairs (bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) i j)
      X₀ X₀) : ℝ) - #(pairs G X₀ X₀) / (K : ℝ) ^ 2| ≤ 2 * (K : ℝ) ^ 2 := by
    intro i j
    rw [card_pairs_self_two _ X₀, card_pairs_self_two G X₀, pairs_slice_00 d0 κ ρ τ G i j]
    have h1 := abs_card_filter_sub_le _ κ Fintype.card_pos hκ (i, j)
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    push_cast at h1 ⊢
    have e1 : (K : ℝ) * K = (K : ℝ) ^ 2 := by ring
    rw [e1] at h1
    rw [abs_le] at h1 ⊢
    constructor
    · have e : 2 * ((#(((pairs G X₀ X₀).filter fun p => bipOrd p.1 < bipOrd p.2).filter
          fun p => κ p = (i, j)) : ℕ) : ℝ) - 2 * ((#((pairs G X₀ X₀).filter
          fun p => bipOrd p.1 < bipOrd p.2) : ℕ) : ℝ) / (K : ℝ) ^ 2 =
          2 * (((#(((pairs G X₀ X₀).filter fun p => bipOrd p.1 < bipOrd p.2).filter
          fun p => κ p = (i, j)) : ℕ) : ℝ) - ((#((pairs G X₀ X₀).filter
          fun p => bipOrd p.1 < bipOrd p.2) : ℕ) : ℝ) / (K : ℝ) ^ 2) := by ring
      rw [e]; linarith [h1.1]
    · have e : 2 * ((#(((pairs G X₀ X₀).filter fun p => bipOrd p.1 < bipOrd p.2).filter
          fun p => κ p = (i, j)) : ℕ) : ℝ) - 2 * ((#((pairs G X₀ X₀).filter
          fun p => bipOrd p.1 < bipOrd p.2) : ℕ) : ℝ) / (K : ℝ) ^ 2 =
          2 * (((#(((pairs G X₀ X₀).filter fun p => bipOrd p.1 < bipOrd p.2).filter
          fun p => κ p = (i, j)) : ℕ) : ℝ) - ((#((pairs G X₀ X₀).filter
          fun p => bipOrd p.1 < bipOrd p.2) : ℕ) : ℝ) / (K : ℝ) ^ 2) := by ring
      rw [e]; linarith [h1.2]
  refine ⟨bipLab X₀ Xcl d0 κ ρ τ, ⟨hloc, ?_, ?_, ?_, hexc, hinn, ?_⟩⟩
  · -- (ii) cover
    intro u v hadj hu hv
    exact ⟨(bipLab X₀ Xcl d0 κ ρ τ u v).1, (bipLab X₀ Xcl d0 κ ρ τ u v).2, hadj, hu, hv,
      Prod.mk.eta.symm, (bipLab_symm d0 κ ρ τ hX hd hv hu).trans Prod.mk.eta.symm⟩
  · -- (ii) uniqueness
    intro i j k l u v h1 h2
    have := h1.2.2.2.1.symm.trans h2.2.2.2.1
    exact Prod.mk.inj this
  · -- (iii)
    intro i j
    have a00 := h00 i j
    have aexc := hexc i j
    have ainn := hinn i j
    set H := bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) i j with hH
    have decH : #(pairs H (X₀ ∪ clusterUnion Xcl) (X₀ ∪ clusterUnion Xcl)) =
        #(pairs H X₀ X₀) + #(pairs H X₀ (clusterUnion Xcl)) +
        (#(pairs H X₀ (clusterUnion Xcl)) + #(pairs H (clusterUnion Xcl) (clusterUnion Xcl))) := by
      rw [card_pairs_union_left H hdX, card_pairs_union_right H X₀ hdX,
        card_pairs_union_right H (clusterUnion Xcl) hdX, card_pairs_comm H (clusterUnion Xcl) X₀]
    have decG : #(pairs G (X₀ ∪ clusterUnion Xcl) (X₀ ∪ clusterUnion Xcl)) =
        #(pairs G X₀ X₀) + #(pairs G X₀ (clusterUnion Xcl)) +
        (#(pairs G X₀ (clusterUnion Xcl)) + #(pairs G (clusterUnion Xcl) (clusterUnion Xcl))) := by
      rw [card_pairs_union_left G hdX, card_pairs_union_right G X₀ hdX,
        card_pairs_union_right G (clusterUnion Xcl) hdX, card_pairs_comm G (clusterUnion Xcl) X₀]
    obtain ⟨P, hP⟩ : ∃ P, #(pairs G (X₀ ∪ clusterUnion Xcl) (X₀ ∪ clusterUnion Xcl)) = P :=
      ⟨_, rfl⟩
    rw [hP] at decG ⊢
    set M := max (Fintype.card V : ℝ) (P : ℝ) with hM
    have hle : ∀ x : ℕ, x ≤ P → ε₂ * max (Fintype.card V : ℝ) x / (K : ℝ) ^ 2 ≤
        ε₂ * M / (K : ℝ) ^ 2 := by
      intro x hx
      apply div_le_div_of_nonneg_right _ hK2.le
      apply mul_le_mul_of_nonneg_left _ hε₂
      exact max_le_max le_rfl (by exact_mod_cast hx)
    have l1 := hle _ (show #(pairs G X₀ (clusterUnion Xcl)) ≤ P by omega)
    have l2 := hle _ (show #(pairs G (clusterUnion Xcl) (clusterUnion Xcl)) ≤ P by omega)
    have h4 := hbig M (le_max_left _ _)
    have e2 : ∀ x : ℝ, 2 * ε₂ * x / (K : ℝ) ^ 2 = 2 * (ε₂ * x / (K : ℝ) ^ 2) := fun x => by ring
    rw [e2] at aexc ainn
    have e9 : 9 * ε₂ * M / (K : ℝ) ^ 2 = 9 * (ε₂ * M / (K : ℝ) ^ 2) := by ring
    have eP : (P : ℝ) / (K : ℝ) ^ 2 = (#(pairs G X₀ X₀) : ℝ) / (K : ℝ) ^ 2 +
        (#(pairs G X₀ (clusterUnion Xcl)) : ℝ) / (K : ℝ) ^ 2 +
        (#(pairs G X₀ (clusterUnion Xcl)) : ℝ) / (K : ℝ) ^ 2 +
        (#(pairs G (clusterUnion Xcl) (clusterUnion Xcl)) : ℝ) / (K : ℝ) ^ 2 := by
      rw [decG]; push_cast; ring
    rw [decH, e9, eP]
    push_cast
    rw [abs_le] at a00 aexc ainn ⊢
    constructor <;> linarith [a00.1, a00.2, aexc.1, aexc.2, ainn.1, ainn.2]
  · -- (vi)
    intro i j v hv
    set H := bipSlice G (X₀ ∪ clusterUnion Xcl) (bipLab X₀ Xcl d0 κ ρ τ) i j with hH
    rw [neighboursIn_union_of_disjoint H hdX v]
    have hN : neighboursIn H (clusterUnion Xcl) v =
        #((G.neighborFinset v).filter fun w => w ∈ Xcl i ∧ ρ i (v, w) = j) :=
      nIn_slice_eq (G := G) (P := fun w => w ∈ Xcl i ∧ ρ i (v, w) = j) (fun w => by
        simp only [hH, bipSlice_adj]
        constructor
        · rintro ⟨⟨hadj, -, -, hl, -⟩, hw⟩
          obtain ⟨a, ha⟩ := mem_clusterUnion.mp hw
          rw [bipLab_0c d0 κ ρ τ hX hd hv ha] at hl
          obtain ⟨rfl, hj⟩ := Prod.mk.inj hl
          exact ⟨hadj, ha, hj⟩
        · rintro ⟨hadj, hw, hj⟩
          have hwX : w ∈ clusterUnion Xcl := mem_clusterUnion.mpr ⟨i, hw⟩
          exact ⟨⟨hadj, mem_union_left _ hv, mem_union_right _ hwX,
            by rw [bipLab_0c d0 κ ρ τ hX hd hv hw, hj],
            by rw [bipLab_c0 d0 κ ρ τ hX hd hw hv, hj]⟩, hwX⟩)
    have hc := abs_combine hKR (hρ2 i v hv j) (hP2 v hv i) htK
    rw [← hN] at hc
    have h0 : (neighboursIn H X₀ v : ℝ) ≤ ε₁ * Fintype.card V / (K : ℝ) ^ 2 := by
      have a1 : (neighboursIn H X₀ v : ℝ) ≤ #X₀ := by
        exact_mod_cast DenseHamDecomp.neighboursIn_le_card H X₀ v
      have a2 : ε * Fintype.card V ≤ ε₁ * Fintype.card V / (K : ℝ) ^ 2 := by
        rw [le_div_iff₀ hK2]
        have := mul_le_mul_of_nonneg_right hεK hn0
        linarith
      linarith
    have h0' : (0 : ℝ) ≤ neighboursIn H X₀ v := Nat.cast_nonneg _
    have e2 : 2 * (ε₁ * Fintype.card V) / (K : ℝ) ^ 2 = 2 * (ε₁ * Fintype.card V / (K : ℝ) ^ 2) := by
      ring
    have e4 : 4 * ε₁ * Fintype.card V / (K : ℝ) ^ 2 = 4 * (ε₁ * Fintype.card V / (K : ℝ) ^ 2) := by
      ring
    rw [e2] at hc
    rw [e4]
    push_cast
    rw [abs_le] at hc ⊢
    constructor <;> linarith [hc.1, hc.2]

/-- **Lemma 4.3.2.** Let `A₀, A₁, …, A_K, B₀, B₁, …, B_K` be a `(K, m, ε, ε₁, ε₂)`-partition for
`G` with `8K⁴ε ≤ ε₁²`, `K²ε ≤ ε₁` and `n ≥ N₀(K, ε₁, ε₂)`. Then there are localized slices
`H^A_{ij} = bipSlice G A' σA i j` and `H^B_{ij} = bipSlice G B' σB i j` satisfying (i)–(vi). -/
theorem lemma_4_3_2 (K : ℕ) (hK : 0 < K) (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (m : ℕ) (ε : ℝ) (A A₀ B B₀ : Finset V) (Acl Bcl : Fin K → Finset V),
      IsBipKPart G K m ε ε₁ ε₂ A A₀ B B₀ Acl Bcl → N₀ ≤ Fintype.card V →
      8 * (K : ℝ) ^ 4 * ε ≤ ε₁ ^ 2 → (K : ℝ) ^ 2 * ε ≤ ε₁ →
      ∃ σA σB : V → V → Fin K × Fin K,
        IsLocSlices G K ε₁ ε₂ A₀ Acl σA ∧ IsLocSlices G K ε₁ ε₂ B₀ Bcl σB := by
  refine ⟨⌈4 * (K : ℝ) ^ 4 / ε₂ + 4 * (K : ℝ) ^ 2 / ε₁⌉₊, ?_⟩
  intro V _ _ G _ m ε A A₀ B B₀ Acl Bcl hP hN hε hεK
  have hNR : 4 * (K : ℝ) ^ 4 / ε₂ + 4 * (K : ℝ) ^ 2 / ε₁ ≤ Fintype.card V := Nat.ceil_le.mp hN
  have hn₂ : 4 * (K : ℝ) ^ 4 ≤ ε₂ * Fintype.card V := by
    have h1 : 0 ≤ 4 * (K : ℝ) ^ 2 / ε₁ := by positivity
    have h2 : 4 * (K : ℝ) ^ 4 / ε₂ ≤ Fintype.card V := by linarith
    rw [div_le_iff₀ hε₂] at h2; linarith
  have hn₁ : 4 * (K : ℝ) ^ 2 ≤ ε₁ * Fintype.card V := by
    have h1 : 0 ≤ 4 * (K : ℝ) ^ 4 / ε₂ := by positivity
    have h2 : 4 * (K : ℝ) ^ 2 / ε₁ ≤ Fintype.card V := by linarith
    rw [div_le_iff₀ hε₁] at h2; linarith
  have hpart := hP.part
  have hcA : (#A₀ : ℝ) ≤ ε * Fintype.card V :=
    le_trans (by exact_mod_cast card_le_card (subset_union_left : A₀ ⊆ A₀ ∪ B₀)) hpart.card_exc
  have hcB : (#B₀ : ℝ) ≤ ε * Fintype.card V :=
    le_trans (by exact_mod_cast card_le_card (subset_union_right : B₀ ⊆ A₀ ∪ B₀)) hpart.card_exc
  have P2A := hP.P2A
  have P3A := hP.P3A
  have P4A := hP.P4A
  have P5A := hP.P5A
  have P2B := hP.P2B
  have P3B := hP.P3B
  have P4B := hP.P4B
  have P5B := hP.P5B
  rw [← hP.unionA] at P2A P3A P4A P5A
  rw [← hP.unionB] at P2B P3B P4B P5B
  obtain ⟨σA, hA⟩ := exists_side_slices G hK A₀ Acl hpart.disj_A
    (fun i => disjoint_of_subset_right subset_union_left (hpart.disj_A_exc i)) hcA
    (fun v _ i => P2A v i) P3A P4A P5A hε₂.le hn₂ hn₁ hε hεK
  obtain ⟨σB, hB⟩ := exists_side_slices G hK B₀ Bcl hpart.disj_B
    (fun i => disjoint_of_subset_right subset_union_right (hpart.disj_B_exc i)) hcB
    (fun v _ i => P2B v i) P3B P4B P5B hε₂.le hn₂ hn₁ hε hεK
  exact ⟨σA, σB, hA, hB⟩

end Lemma432

end CKLOT
