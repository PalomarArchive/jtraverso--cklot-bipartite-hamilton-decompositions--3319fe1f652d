/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipLemma435

/-!
# Lemma 4.3.5

Let `(G, A, A₀, B, B₀)` be an `(ε, ε', K, D)`-bi-framework with localized slices `H^A_{ij}`,
`H^B_{ij}` (`IsLocSlices`), `PA = 2e(A')`, `PB = 2e(B')` (ordered pairs). By (BFR2)
`PA = PB + (a − b)D`, i.e. `e(A') = (a + q + c)D/2`, `e(B') = (b + q + c)D/2` with `b + q = ⌊PB/D⌋`
and `c = (PB mod D)/D`. In integer form the memoir's parameters are

* `⌊ℓ_a⌋ = ellA435`: `0` if `PA < 2ε₃n`; `a − b` if `PA ≥ 2ε₃n > PB`; `⌊PA/D⌋` otherwise;
* `⌊ℓ_b⌋ = ellB435`: `0` if `PB < 2ε₃n`, `⌊PB/D⌋` otherwise;
* `t* = tstar435 = K²⌊(PB mod D)t/(DK²)⌋` (the largest multiple of `K²` that is at most `ct`) if
  `PB ≥ 2ε₃n`, else `0`.

`lemma_4_3_5`: every `H^A_{ij}` has a decomposition `IsSliceSys` into `t` path systems with
interior vertices in `A₀`, `t*` of size `⌊ℓ_a⌋ + 1` and `t − t*` of size `⌊ℓ_a⌋`, and a leftover
of maximum degree `≤ ⌊13ε₄D/K²⌋`; the same for `H^B_{ij}` with `⌊ℓ_b⌋`; and
`⌊ℓ_a⌋ − ⌊ℓ_b⌋ = a − b`, `⌊ℓ_a⌋, ⌊ℓ_b⌋ ≤ 400εn` (so every path system has at most `400εn + 1`
edges, which is the memoir's (iii) `e(P_s) ≤ √ε n` for `ε ≤ 1/800²` and `n ≥ 2/√ε`).

The hierarchy `ε ≪ ε' ≪ ε₁ ≪ ε₂ ≪ ε₃ ≪ ε₄ ≪ 1/K` is made explicit:
`K²ε ≤ ε₁`, `K²ε' ≤ 5ε₁`, `48000ε₁ ≤ 1`, `9ε₂ ≤ 2ε₃²`, `1000ε₃ ≤ ε₄`, `16K²ε₃ ≤ ε₄`,
`ε₄ ≤ 1/100`, and `n` large: `800K² ≤ ε₄n`, `400K⁴ ≤ ε₄n`, `K⁴ ≤ ε₃ε₄n`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `⌊ℓ_a⌋` of Lemma 4.3.5 (`n = |G|`, `a = |A₀|`, `b = |B₀|`, `PA = 2e(A')`, `PB = 2e(B')`). -/
noncomputable def ellA435 (ε₃ : ℝ) (n D a b PA PB : ℕ) : ℕ :=
  if 2 * ε₃ * n ≤ (PA : ℝ) then (if 2 * ε₃ * n ≤ (PB : ℝ) then PA / D else a - b) else 0

/-- `⌊ℓ_b⌋` of Lemma 4.3.5. -/
noncomputable def ellB435 (ε₃ : ℝ) (n D PB : ℕ) : ℕ :=
  if 2 * ε₃ * n ≤ (PB : ℝ) then PB / D else 0

/-- `t*` of Lemma 4.3.5. -/
noncomputable def tstar435 (ε₃ : ℝ) (n D K t PB : ℕ) : ℕ :=
  if 2 * ε₃ * n ≤ (PB : ℝ) then K ^ 2 * ((PB % D) * t / (D * K ^ 2)) else 0

/-- Bounds for `t*`: `t*·D ≤ ρt < (t* + K²)·D` for `ρ = PB mod D`. -/
theorem tstar_bounds {ρ t D K : ℕ} (hD : 0 < D) (hK : 0 < K) :
    K ^ 2 * (ρ * t / (D * K ^ 2)) * D ≤ ρ * t ∧
      ρ * t < (K ^ 2 * (ρ * t / (D * K ^ 2)) + K ^ 2) * D := by
  have hDK : 0 < D * K ^ 2 := by positivity
  have h1 := Nat.div_add_mod (ρ * t) (D * K ^ 2)
  have h2 := Nat.mod_lt (ρ * t) hDK
  set q := ρ * t / (D * K ^ 2)
  constructor
  · have : K ^ 2 * q * D = D * K ^ 2 * q := by ring
    omega
  · have : (K ^ 2 * q + K ^ 2) * D = D * K ^ 2 * q + D * K ^ 2 := by ring
    omega


/-- Case 3 bounds for one side (`Y = PX/2K²`). -/
theorem case3_bounds {PX D t ts ρ K : ℕ} {n ε₃ ε₄ : ℝ} (hDR : (0 : ℝ) < D)
    (hK2 : (0 : ℝ) < (K : ℝ) ^ 2) (ht : (t : ℝ) = (1 - 20 * ε₄) * D / (2 * (K : ℝ) ^ 2))
    (hPXρ : PX % D = ρ) (htsR1 : (ts : ℝ) * D ≤ ρ * t) (htsR2 : (ρ : ℝ) * t < (ts + (K : ℝ) ^ 2) * D)
    (hbig : 2 * ε₃ * n ≤ (PX : ℝ)) (hn'' : (K : ℝ) ^ 4 ≤ ε₃ * ε₄ * n) (hε₄0 : 0 ≤ ε₄)
    (hε₃ : 0 < ε₃) :
    2 * ε₃ * n ≤ (PX : ℝ) ∧ ∃ Y : ℝ, Y ≤ (PX : ℝ) / (2 * (K : ℝ) ^ 2) ∧
      (PX : ℝ) / (2 * (K : ℝ) ^ 2) ≤ (1 + 400 * ε₃) * Y ∧ (K : ℝ) ^ 2 ≤ ε₄ * Y ∧
      (1 - 20 * ε₄) * Y - (K : ℝ) ^ 2 ≤ ((PX / D * t + ts : ℕ) : ℝ) ∧
      ((PX / D * t + ts : ℕ) : ℝ) ≤ (1 - 20 * ε₄) * Y := by
  refine ⟨hbig, (PX : ℝ) / (2 * (K : ℝ) ^ 2), le_rfl, ?_, ?_, ?_⟩
  · have : 0 ≤ (PX : ℝ) / (2 * (K : ℝ) ^ 2) := by positivity
    have : 0 ≤ ε₃ * ((PX : ℝ) / (2 * (K : ℝ) ^ 2)) := by positivity
    linarith
  · rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have h1 : (K : ℝ) ^ 4 ≤ ε₄ * (ε₃ * n) := by linarith
    have h2 : ε₄ * (2 * ε₃ * n) ≤ ε₄ * PX := mul_le_mul_of_nonneg_left hbig hε₄0
    have e : (K : ℝ) ^ 2 * (2 * (K : ℝ) ^ 2) = 2 * (K : ℝ) ^ 4 := by ring
    rw [e]
    linarith
  · have hdm := Nat.div_add_mod PX D
    rw [hPXρ] at hdm
    have hdmR : (PX : ℝ) = D * (PX / D : ℕ) + ρ := by exact_mod_cast hdm.symm
    have key1 : (1 - 20 * ε₄) * ((PX : ℝ) / (2 * (K : ℝ) ^ 2)) * D = (PX : ℝ) * t := by
      rw [ht]; field_simp
    have key2 : (PX : ℝ) * t = ((PX / D : ℕ) : ℝ) * t * D + ρ * t := by rw [hdmR]; ring
    have hcast : ((PX / D * t + ts : ℕ) : ℝ) = ((PX / D : ℕ) : ℝ) * t + ts := by push_cast; ring
    rw [hcast]
    constructor
    · have : ((1 - 20 * ε₄) * ((PX : ℝ) / (2 * (K : ℝ) ^ 2)) - (K : ℝ) ^ 2) * D ≤
          (((PX / D : ℕ) : ℝ) * t + ts) * D := by
        have e1 : ((1 - 20 * ε₄) * ((PX : ℝ) / (2 * (K : ℝ) ^ 2)) - (K : ℝ) ^ 2) * D =
            (1 - 20 * ε₄) * ((PX : ℝ) / (2 * (K : ℝ) ^ 2)) * D - (K : ℝ) ^ 2 * D := by ring
        have e2 : (((PX / D : ℕ) : ℝ) * t + ts) * D = ((PX / D : ℕ) : ℝ) * t * D + ts * D := by
          ring
        have e3 : ((ts : ℝ) + (K : ℝ) ^ 2) * D = ts * D + (K : ℝ) ^ 2 * D := by ring
        linarith
      exact le_of_mul_le_mul_right this hDR
    · have : (((PX / D : ℕ) : ℝ) * t + ts) * D ≤
          (1 - 20 * ε₄) * ((PX : ℝ) / (2 * (K : ℝ) ^ 2)) * D := by
        have e2 : (((PX / D : ℕ) : ℝ) * t + ts) * D = ((PX / D : ℕ) : ℝ) * t * D + ts * D := by
          ring
        linarith
      exact le_of_mul_le_mul_right this hDR

/-- Case 2 bounds for the side `A` (`Y = (a − b)D/2K²`). -/
theorem case2_bounds {PA PB D t K d : ℕ} {n ε₃ ε₄ : ℝ} (hbA : 2 * ε₃ * n ≤ (PA : ℝ))
    (hbal : (PA : ℝ) = PB + (d : ℝ) * D) (hbB : (PB : ℝ) < 2 * ε₃ * n) (hD : n ≤ 200 * D)
    (hd : (1 : ℝ) ≤ d) (hn' : 400 * (K : ℝ) ^ 4 ≤ ε₄ * n)
    (ht : (t : ℝ) = (1 - 20 * ε₄) * D / (2 * (K : ℝ) ^ 2)) (hε₃ : 0 < ε₃) (hε₄0 : 0 ≤ ε₄)
    (hDR : (0 : ℝ) < D) (hK2 : (0 : ℝ) < (K : ℝ) ^ 2) :
    2 * ε₃ * n ≤ (PA : ℝ) ∧ ∃ Y : ℝ, Y ≤ (PA : ℝ) / (2 * (K : ℝ) ^ 2) ∧
      (PA : ℝ) / (2 * (K : ℝ) ^ 2) ≤ (1 + 400 * ε₃) * Y ∧ (K : ℝ) ^ 2 ≤ ε₄ * Y ∧
      (1 - 20 * ε₄) * Y - (K : ℝ) ^ 2 ≤ ((d * t + 0 : ℕ) : ℝ) ∧
      ((d * t + 0 : ℕ) : ℝ) ≤ (1 - 20 * ε₄) * Y := by
  have hPB0 : (0 : ℝ) ≤ PB := Nat.cast_nonneg _
  have hdD : (D : ℝ) ≤ d * D := by nlinarith
  have e : ((d * t + 0 : ℕ) : ℝ) = (1 - 20 * ε₄) * ((d : ℝ) * D / (2 * (K : ℝ) ^ 2)) := by
    push_cast; rw [ht]; ring
  refine ⟨hbA, (d : ℝ) * D / (2 * (K : ℝ) ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  · rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : (PB : ℝ) ≤ 400 * ε₃ * D := by
      have : 2 * ε₃ * n ≤ 2 * ε₃ * (200 * D) := mul_le_mul_of_nonneg_left hD (by positivity)
      linarith
    have h2 : 400 * ε₃ * (D : ℝ) ≤ 400 * ε₃ * ((d : ℝ) * D) :=
      mul_le_mul_of_nonneg_left hdD (by positivity)
    have e1 : (1 + 400 * ε₃) * ((d : ℝ) * D) = (d : ℝ) * D + 400 * ε₃ * ((d : ℝ) * D) := by ring
    linarith
  · rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have h1 : 400 * (K : ℝ) ^ 4 ≤ ε₄ * (200 * D) := by
      have := mul_le_mul_of_nonneg_left hD hε₄0
      linarith
    have h2 : ε₄ * (D : ℝ) ≤ ε₄ * ((d : ℝ) * D) := mul_le_mul_of_nonneg_left hdD hε₄0
    have e : (K : ℝ) ^ 2 * (2 * (K : ℝ) ^ 2) = 2 * (K : ℝ) ^ 4 := by ring
    rw [e]
    linarith
  · rw [e]; linarith
  · rw [e]

set_option maxHeartbeats 1000000 in
/-- **Lemma 4.3.5.** -/
theorem lemma_4_3_5 {G : SimpleGraph V} [DecidableRel G.Adj] {ε ε' ε₁ ε₂ ε₃ ε₄ : ℝ}
    {K D t : ℕ} {A A₀ B B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    {σA σB : V → V → Fin K × Fin K}
    (hB : IsBiFramework G ε ε' K D A A₀ B B₀)
    (hSA : IsLocSlices G K ε₁ ε₂ A₀ Acl σA) (hSB : IsLocSlices G K ε₁ ε₂ B₀ Bcl σB)
    (hAcl : clusterUnion Acl = A) (hBcl : clusterUnion Bcl = B)
    (hK : 0 < K) (hε0 : 0 ≤ ε) (hKε : (K : ℝ) ^ 2 * ε ≤ ε₁) (hεε₁ : ε ≤ ε₁)
    (hε' : (K : ℝ) ^ 2 * ε' ≤ 5 * ε₁) (hε₁ : 48000 * ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂)
    (hε₂ : 9 * ε₂ ≤ 2 * ε₃ ^ 2) (hε₃ : 0 < ε₃) (h34 : 1000 * ε₃ ≤ ε₄)
    (h34' : 16 * (K : ℝ) ^ 2 * ε₃ ≤ ε₄) (hε₄ : ε₄ ≤ 1 / 100)
    (hD : (Fintype.card V : ℝ) ≤ 200 * D) (hn : 800 * (K : ℝ) ^ 2 ≤ ε₄ * Fintype.card V)
    (hn' : 400 * (K : ℝ) ^ 4 ≤ ε₄ * Fintype.card V)
    (hn'' : (K : ℝ) ^ 4 ≤ ε₃ * ε₄ * Fintype.card V)
    (ht : (t : ℝ) = (1 - 20 * ε₄) * D / (2 * (K : ℝ) ^ 2)) :
    ellA435 ε₃ (Fintype.card V) D #A₀ #B₀ #(pairs G (A ∪ A₀) (A ∪ A₀)) #(pairs G (B ∪ B₀) (B ∪ B₀))
        + #B₀ = ellB435 ε₃ (Fintype.card V) D #(pairs G (B ∪ B₀) (B ∪ B₀)) + #A₀ ∧
      (ellA435 ε₃ (Fintype.card V) D #A₀ #B₀ #(pairs G (A ∪ A₀) (A ∪ A₀))
        #(pairs G (B ∪ B₀) (B ∪ B₀)) : ℝ) ≤ 400 * ε * Fintype.card V ∧
      (ellB435 ε₃ (Fintype.card V) D #(pairs G (B ∪ B₀) (B ∪ B₀)) : ℝ) ≤
        400 * ε * Fintype.card V ∧
      tstar435 ε₃ (Fintype.card V) D K t #(pairs G (B ∪ B₀) (B ∪ B₀)) < t ∧
      K ^ 2 ∣ tstar435 ε₃ (Fintype.card V) D K t #(pairs G (B ∪ B₀) (B ∪ B₀)) ∧
      (∀ i j, ∃ F Q P, IsSliceSys (bipSlice G (A₀ ∪ clusterUnion Acl) σA i j) A₀ t
        (ellA435 ε₃ (Fintype.card V) D #A₀ #B₀ #(pairs G (A ∪ A₀) (A ∪ A₀))
          #(pairs G (B ∪ B₀) (B ∪ B₀)))
        (tstar435 ε₃ (Fintype.card V) D K t #(pairs G (B ∪ B₀) (B ∪ B₀)))
        ⌊13 * ε₄ * D / (K : ℝ) ^ 2⌋₊ F Q P) ∧
      (∀ i j, ∃ F Q P, IsSliceSys (bipSlice G (B₀ ∪ clusterUnion Bcl) σB i j) B₀ t
        (ellB435 ε₃ (Fintype.card V) D #(pairs G (B ∪ B₀) (B ∪ B₀)))
        (tstar435 ε₃ (Fintype.card V) D K t #(pairs G (B ∪ B₀) (B ∪ B₀)))
        ⌊13 * ε₄ * D / (K : ℝ) ^ 2⌋₊ F Q P) := by
  classical
  set n := Fintype.card V with hn_def
  set PA := #(pairs G (A ∪ A₀) (A ∪ A₀)) with hPA
  set PB := #(pairs G (B ∪ B₀) (B ∪ B₀)) with hPB
  set a := #A₀ with ha
  set b := #B₀ with hb
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hε₄0 : 0 ≤ ε₄ := by linarith
  have hε₁0 : 0 ≤ ε₁ := hε0.trans hεε₁
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hnpos : (0 : ℝ) < n := by
    by_contra h
    push Not at h
    have : ε₄ * (n : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε₄0 h
    linarith
  have hDpos : 0 < D := by
    have : (0 : ℝ) < D := by linarith
    exact_mod_cast this
  have hDR : (0 : ℝ) < D := by exact_mod_cast hDpos
  obtain ⟨-, nd2, -, -⟩ := num_435 hK2 hD hn0 ht hε₁0 hε₁ hε₄0 hε₄ hn
  have ht0 : 0 < t := by
    have : (1 : ℝ) ≤ t := by
      have : 0 ≤ 5 * ε₁ * (n : ℝ) / (K : ℝ) ^ 2 := by positivity
      linarith
    have : (1 : ℕ) ≤ t := by exact_mod_cast this
    omega
  -- balance: `PA = PB + (a − b) D`
  have hab : b ≤ a := hB.b_le_a
  have hbal : PA = PB + (a - b) * D := by
    have h := hB.bal.b1
    rw [card_union_of_disjoint hB.part.1, card_union_of_disjoint hB.part.2.1, hB.card_eq] at h
    have : ((PA : ℕ) : ℤ) = PB + ((a - b : ℕ) : ℤ) * D := by
      rw [Nat.cast_sub hab]; push_cast at h ⊢; linarith
    exact_mod_cast this
  have hsmallA : (a : ℝ) ≤ ε * n := by
    have := hB.small; push_cast at this; have : (0 : ℝ) ≤ b := Nat.cast_nonneg _; linarith
  have hsmallB : (b : ℝ) ≤ ε * n := by
    have := hB.small; push_cast at this; have : (0 : ℝ) ≤ a := Nat.cast_nonneg _; linarith
  have hε₃small : 2 * ε₃ * (n : ℝ) ≤ D := by
    have : 2 * ε₃ * (n : ℝ) ≤ 2 * ε₃ * (200 * D) := mul_le_mul_of_nonneg_left hD (by positivity)
    nlinarith
  -- generic bound `PX/D ≤ 400εn`
  have hdivbound : ∀ PX : ℕ, (PX : ℝ) ≤ 2 * ε * (n : ℝ) ^ 2 → ((PX / D : ℕ) : ℝ) ≤ 400 * ε * n := by
    intro PX hPX
    refine (Nat.cast_div_le).trans ?_
    rw [div_le_iff₀ hDR]
    have : 2 * ε * (n : ℝ) ^ 2 ≤ 2 * ε * n * (200 * D) := by
      have := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * ε * n)
      nlinarith
    nlinarith
  have hrB : PB ≤ PA := by rw [hbal]; omega
  -- the side lemma, both sides
  have sideA := fun (L ts : ℕ) hts hcase => side_slice_sys (t := t) (L := L) (ts := ts) hSA hAcl
    (fun v hv => hB.bal.b2 v (mem_union_left _ hv)) hB.halfA hB.intA hsmallA hK hε0 hKε hεε₁ hε'
    hε₁ hε₂0 hε₂ hε₃ h34 h34' hε₄ hD hn ht hts hcase
  have sideB := fun (L ts : ℕ) hts hcase => side_slice_sys (t := t) (L := L) (ts := ts) hSB hBcl
    (fun v hv => hB.bal.b2 v (mem_union_right _ hv)) hB.halfB hB.intB hsmallB hK hε0 hKε hεε₁ hε'
    hε₁ hε₂0 hε₂ hε₃ h34 h34' hε₄ hD hn ht hts hcase
  have ePA : #(pairs G (A₀ ∪ A) (A₀ ∪ A)) = PA := by rw [hPA, union_comm]
  have ePB : #(pairs G (B₀ ∪ B) (B₀ ∪ B)) = PB := by rw [hPB, union_comm]
  by_cases hbA : 2 * ε₃ * (n : ℝ) ≤ PA
  · by_cases hbB : 2 * ε₃ * (n : ℝ) ≤ PB
    · -- Case 3
      simp only [ellA435, ellB435, tstar435, if_pos hbA, if_pos hbB]
      set ρ := PB % D with hρ
      have hρA : PA % D = ρ := by rw [hbal, Nat.add_mul_mod_self_right]
      have hρD : ρ < D := Nat.mod_lt _ hDpos
      obtain ⟨tb1, tb2⟩ := tstar_bounds (ρ := ρ) (t := t) hDpos hK
      set ts := K ^ 2 * (ρ * t / (D * K ^ 2)) with hts_def
      have htsR1 : (ts : ℝ) * D ≤ ρ * t := by exact_mod_cast tb1
      have htsR2 : (ρ : ℝ) * t < (ts + (K : ℝ) ^ 2) * D := by exact_mod_cast tb2
      have hts : ts < t := by
        have h1 : ts * D < t * D := by
          calc ts * D ≤ ρ * t := tb1
            _ < D * t := Nat.mul_lt_mul_of_pos_right hρD ht0
            _ = t * D := mul_comm _ _
        exact Nat.lt_of_mul_lt_mul_right h1
      refine ⟨?_, hdivbound PA hB.eA, hdivbound PB hB.eB, hts, dvd_mul_right _ _,
        fun i j => ?_, fun i j => ?_⟩
      · rw [hbal, Nat.add_mul_div_right _ _ hDpos]; omega
      · exact sideA (PA / D) ts hts (Or.inr (by
          rw [ePA]; exact case3_bounds hDR hK2 ht hρA htsR1 htsR2 hbA hn'' hε₄0 hε₃)) i j
      · exact sideB (PB / D) ts hts (Or.inr (by
          rw [ePB]; exact case3_bounds hDR hK2 ht rfl htsR1 htsR2 hbB hn'' hε₄0 hε₃)) i j
    · -- Case 2
      push Not at hbB
      simp only [ellA435, ellB435, tstar435, if_pos hbA, if_neg (not_le.2 hbB)]
      have hgt : b < a := by
        by_contra h
        have : a - b = 0 := by omega
        rw [this, zero_mul, add_zero] at hbal
        rw [hbal] at hbA
        linarith
      have hab1 : (1 : ℝ) ≤ ((a - b : ℕ) : ℝ) := by
        have : 1 ≤ a - b := by omega
        exact_mod_cast this
      refine ⟨by omega, ?_, by simp; positivity, ht0, dvd_zero _, fun i j => ?_, fun i j => ?_⟩
      · have : ((a - b : ℕ) : ℝ) ≤ a := by exact_mod_cast Nat.sub_le a b
        linarith
      · have hbalR : (PA : ℝ) = PB + ((a - b : ℕ) : ℝ) * D := by rw [hbal]; push_cast; ring
        exact sideA (a - b) 0 ht0 (Or.inr (by
          rw [ePA]; exact case2_bounds hbA hbalR hbB hD hab1 hn' ht hε₃ hε₄0 hDR hK2)) i j
      · exact sideB 0 0 ht0 (Or.inl ⟨by rw [ePB]; exact_mod_cast hbB, rfl, rfl⟩) i j
  · -- Case 1
    push Not at hbA
    have hbB : (PB : ℝ) < 2 * ε₃ * n := lt_of_le_of_lt (by exact_mod_cast hrB) hbA
    simp only [ellA435, ellB435, tstar435, if_neg (not_le.2 hbA), if_neg (not_le.2 hbB)]
    have heq : a = b := by
      by_contra h
      have h1 : 1 ≤ a - b := by omega
      have : D ≤ PA := by rw [hbal]; nlinarith
      have : (D : ℝ) ≤ PA := by exact_mod_cast this
      linarith
    refine ⟨by omega, by simp; positivity, by simp; positivity, ht0, dvd_zero _,
      fun i j => ?_, fun i j => ?_⟩
    · exact sideA 0 0 ht0 (Or.inl ⟨by rw [ePA]; exact_mod_cast hbA, rfl, rfl⟩) i j
    · exact sideB 0 0 ht0 (Or.inl ⟨by rw [ePB]; exact_mod_cast hbB, rfl, rfl⟩) i j

end CKLOT
