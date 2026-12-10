/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipSliceSys

/-!
# Lemma 4.3.5, one side

`side_slice_sys`: a localized slice `H = H_{ij}` of a side `(X, X₀, X₁, …, X_K)` of a bi-framework
decomposes into `t` path systems with interior vertices in `X₀`, `t*` of them with `L + 1` edges and
the others with `L` edges, plus a leftover `G_{ij}` (`orientPairs H univ \ F`) of maximum degree at
most `⌊13ε₄D/K²⌋`. The two cases of the memoir's proof are encoded in `hcase`:

* `e(X') < ε₃n`: `L = t* = 0` and `G_{ij} = H` (`Δ(H) ≤ e(H) ≤ e(X') < ε₃ n ≤ 13ε₄D/K²`);
* `e(X') ≥ ε₃n`: a reference value `Y` with `Y ≤ e(X')/K² ≤ (1 + 400ε₃)Y`, `K² ≤ ε₄Y` and
  `(1 − 20ε₄)Y − K² ≤ Lt + t* ≤ (1 − 20ε₄)Y` (Case 3 of the memoir: `Y = e(A')/K²`; Case 2:
  `Y = (a − b)D/2K²`).

Edge numbers `2e(X')` are numbers of ordered pairs (`pairs G X' X'`).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The conclusion of Lemma 4.3.5 for one localized slice `H`: `F` (the edges kept, oriented once)
is split into `Q₁, …, Q_t`, `Q_s` is the edge set of the path system `P_s`, and the leftover
`G_{ij} = H − F` has maximum degree at most `r`. -/
structure IsSliceSys (H : SimpleGraph V) [DecidableRel H.Adj] (X₀ : Finset V) (t L ts r : ℕ)
    (F : Finset (V × V)) (Q : Fin t → Finset (V × V)) (P : Fin t → Finset (List V)) : Prop where
  sub : F ⊆ orientPairs H univ
  card : #F = L * t + ts
  leftover : ∀ v, edgeDeg (orientPairs H univ \ F) v ≤ r
  part_sub : ∀ s, Q s ⊆ F
  part : ∀ p ∈ F, ∃! s, p ∈ Q s
  size : ∀ s, #(Q s) = L ∨ #(Q s) = L + 1
  size_big : #(univ.filter fun s => #(Q s) = L + 1) = ts
  path : ∀ s, IsPathSys H.Adj (P s)
  inner : ∀ s, ∀ p ∈ P s, ∀ v ∈ p.tail.dropLast, v ∈ X₀
  edges : ∀ s u v, psAdj (P s) u v ↔ (u, v) ∈ Q s ∨ (v, u) ∈ Q s

/-- Numerical step (B2): `e − N ≤ 24ε₄e`. -/
theorem num_B2 {e N Y ε₃ ε₄ κ : ℝ} (he1 : (1 - ε₃) * Y ≤ e) (he2 : e ≤ (1 + 802 * ε₃) * Y)
    (hN1 : (1 - 20 * ε₄) * Y - κ ≤ N) (hκ : κ ≤ ε₄ * Y) (h3 : 1000 * ε₃ ≤ ε₄)
    (h4 : ε₄ ≤ 1 / 100) (hε₃ : 0 ≤ ε₃) (hY : 0 ≤ Y) : e - N ≤ 24 * ε₄ * e := by
  have hε₄ : 0 ≤ ε₄ := by linarith
  have h1 : 24 * ε₄ * ((1 - ε₃) * Y) ≤ 24 * ε₄ * e :=
    mul_le_mul_of_nonneg_left he1 (by positivity)
  have h0 : 0 ≤ 3 * ε₄ - 802 * ε₃ - 24 * ε₄ * ε₃ := by nlinarith
  have h2 : 0 ≤ (3 * ε₄ - 802 * ε₃ - 24 * ε₄ * ε₃) * Y := mul_nonneg h0 hY
  nlinarith

theorem div_add_le_div' {X Y c K2 : ℝ} (hK2 : 0 < K2) (h : X + c * K2 ≤ Y) :
    X / K2 + c ≤ Y / K2 := by
  have : (X + c * K2) / K2 = X / K2 + c := by rw [add_div, mul_div_cancel_right₀ _ hK2.ne']
  rw [← this]
  exact div_le_div_of_nonneg_right h hK2.le

/-- The numerical facts of Lemma 4.3.5: (a) `Δ₀ ≤ 2t − 2`, (b) `5ε₁n/K² ≤ t − 1`,
(c) `24ε₄(Δ₀ + 1) ≤ r`, (d) `r ≤ Δ₀ + 1` (before taking floors). -/
theorem num_435 {n D K2 t ε₁ ε₄ : ℝ} (hK2 : 0 < K2) (hD : n ≤ 200 * D) (hn0 : 0 ≤ n)
    (ht : t = (1 - 20 * ε₄) * D / (2 * K2)) (hε₁0 : 0 ≤ ε₁) (hε₁ : 48000 * ε₁ ≤ 1)
    (hε₄0 : 0 ≤ ε₄) (hε₄ : ε₄ ≤ 1 / 100) (hn : 800 * K2 ≤ ε₄ * n) :
    (D / 2 + 5 * ε₁ * n) / K2 + 2 ≤ 2 * t ∧ 5 * ε₁ * n / K2 + 1 ≤ t ∧
      24 * ε₄ * ((D / 2 + 5 * ε₁ * n) / K2 + 1) + 1 ≤ 13 * ε₄ * D / K2 ∧
      13 * ε₄ * D / K2 ≤ (D / 2 + 5 * ε₁ * n) / K2 := by
  have hD0 : 0 ≤ D := by linarith
  have a1 : ε₁ * n ≤ ε₁ * (200 * D) := mul_le_mul_of_nonneg_left hD hε₁0
  have a1' : ε₁ * D ≤ D / 48000 := by nlinarith
  have a2 : ε₄ * n ≤ ε₄ * (200 * D) := mul_le_mul_of_nonneg_left hD hε₄0
  have a3 : ε₄ * D ≤ D / 100 := by nlinarith
  have a5 : ε₄ * (ε₁ * n) ≤ ε₄ * (D / 240) := mul_le_mul_of_nonneg_left (by nlinarith) hε₄0
  have a6 : ε₄ * K2 ≤ K2 / 100 := by nlinarith
  have e2 : 2 * t = (1 - 20 * ε₄) * D / K2 := by rw [ht]; field_simp
  have e3 : t = ((1 - 20 * ε₄) * D / 2) / K2 := by rw [ht]; field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e2]
    exact div_add_le_div' hK2 (by nlinarith)
  · rw [e3, mul_div_assoc]
    have := div_add_le_div' (X := 5 * ε₁ * n) (c := 1) hK2 (Y := (1 - 20 * ε₄) * D / 2)
      (by nlinarith)
    rw [mul_div_assoc] at this
    exact this
  · have e4 : 24 * ε₄ * ((D / 2 + 5 * ε₁ * n) / K2 + 1) + 1 =
        24 * ε₄ * (D / 2 + 5 * ε₁ * n) / K2 + (24 * ε₄ + 1) := by ring
    rw [e4]
    exact div_add_le_div' hK2 (by nlinarith)
  · exact div_le_div_of_nonneg_right (by nlinarith) hK2.le

theorem orientPairs_bipSlice_eq {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ} (S : Finset V)
    (σ : V → V → Fin K × Fin K) (i j : Fin K) :
    orientPairs (bipSlice G S σ i j) S = orientPairs (bipSlice G S σ i j) univ := by
  ext p
  simp only [mem_orientPairs, mem_univ, true_and]
  constructor
  · rintro ⟨⟨-, -, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨(bipSlice_adj.1 h).2.1, (bipSlice_adj.1 h).2.2.1, h⟩, h'⟩

/-- **Lemma 4.3.5, one side, one slice.** -/
theorem side_slice_sys {G : SimpleGraph V} [DecidableRel G.Adj] {ε ε' ε₁ ε₂ ε₃ ε₄ : ℝ}
    {K D t L ts : ℕ} {X X₀ : Finset V} {Xcl : Fin K → Finset V} {σ : V → V → Fin K × Fin K}
    (hS : IsLocSlices G K ε₁ ε₂ X₀ Xcl σ) (hXcl : clusterUnion Xcl = X)
    (hb2 : ∀ v ∈ X₀, G.degree v = D)
    (hhalf : ∀ v ∈ X ∪ X₀, (neighboursIn G (X ∪ X₀) v : ℝ) ≤ G.degree v / 2 + ε * Fintype.card V)
    (hint : ∀ v ∈ X, (neighboursIn G (X ∪ X₀) v : ℝ) ≤ ε' * Fintype.card V)
    (hsmall : (#X₀ : ℝ) ≤ ε * Fintype.card V)
    (hK : 0 < K) (hε0 : 0 ≤ ε) (hKε : (K : ℝ) ^ 2 * ε ≤ ε₁) (hεε₁ : ε ≤ ε₁)
    (hε' : (K : ℝ) ^ 2 * ε' ≤ 5 * ε₁) (hε₁ : 48000 * ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂)
    (hε₂ : 9 * ε₂ ≤ 2 * ε₃ ^ 2) (hε₃ : 0 < ε₃) (h34 : 1000 * ε₃ ≤ ε₄)
    (h34' : 16 * (K : ℝ) ^ 2 * ε₃ ≤ ε₄) (hε₄ : ε₄ ≤ 1 / 100)
    (hD : (Fintype.card V : ℝ) ≤ 200 * D) (hn : 800 * (K : ℝ) ^ 2 ≤ ε₄ * Fintype.card V)
    (ht : (t : ℝ) = (1 - 20 * ε₄) * D / (2 * (K : ℝ) ^ 2)) (hts : ts < t)
    (hcase : ((#(pairs G (X₀ ∪ X) (X₀ ∪ X)) : ℝ) < 2 * ε₃ * Fintype.card V ∧ L = 0 ∧ ts = 0) ∨
      (2 * ε₃ * Fintype.card V ≤ #(pairs G (X₀ ∪ X) (X₀ ∪ X)) ∧ ∃ Y : ℝ,
        Y ≤ #(pairs G (X₀ ∪ X) (X₀ ∪ X)) / (2 * (K : ℝ) ^ 2) ∧
        (#(pairs G (X₀ ∪ X) (X₀ ∪ X)) : ℝ) / (2 * (K : ℝ) ^ 2) ≤ (1 + 400 * ε₃) * Y ∧
        (K : ℝ) ^ 2 ≤ ε₄ * Y ∧ (1 - 20 * ε₄) * Y - (K : ℝ) ^ 2 ≤ ((L * t + ts : ℕ) : ℝ) ∧
        ((L * t + ts : ℕ) : ℝ) ≤ (1 - 20 * ε₄) * Y))
    (i j : Fin K) :
    ∃ F Q P, IsSliceSys (bipSlice G (X₀ ∪ clusterUnion Xcl) σ i j) X₀ t L ts
      ⌊13 * ε₄ * D / (K : ℝ) ^ 2⌋₊ F Q P := by
  classical
  subst hXcl
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  set X' := X₀ ∪ clusterUnion Xcl with hX'
  set H := bipSlice G X' σ i j with hH
  set E := orientPairs H univ with hE
  set r := ⌊13 * ε₄ * D / (K : ℝ) ^ 2⌋₊ with hr_def
  set PX : ℝ := (#(pairs G X' X') : ℝ) with hPX
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hε₄0 : 0 ≤ ε₄ := by linarith
  have hε₁0 : 0 ≤ ε₁ := hε0.trans hεε₁
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  obtain ⟨nd1, nd2, nd3, nd4⟩ := num_435 hK2 hD hn0 ht hε₁0 hε₁ hε₄0 hε₄ hn
  have h2e : (#(pairs H X' X') : ℝ) = 2 * #E := by
    rw [card_pairs_eq_two_mul, orientPairs_bipSlice_eq]; push_cast; ring
  have hEPX : 2 * (#E : ℝ) ≤ PX := by
    rw [← h2e, hPX]
    have hle : #(pairs H X' X') ≤ #(pairs G X' X') :=
      card_le_card (pairs_mono (fun _ _ h => (bipSlice_adj.1 h).1) _ _)
    exact_mod_cast hle
  have hdegR : ∀ v, (H.degree v : ℝ) ≤ ((D : ℝ) / 2 + 5 * ε₁ * n) / (K : ℝ) ^ 2 := fun v => by
    rw [degree_bipSlice]
    exact slice_degree_le_side hS rfl hb2 hhalf hint hK hε0 hεε₁ hε' i j v
  have hy0 : 0 ≤ 13 * ε₄ * D / (K : ℝ) ^ 2 := by positivity
  rcases hcase with ⟨hsm, rfl, rfl⟩ | ⟨hbig, Y, hY1, hY2, hY3, hN1, hN2⟩
  · -- the trivial case
    have hEr : #E ≤ r := by
      apply Nat.le_floor
      have h1 : (#E : ℝ) < ε₃ * n := by linarith
      have h2 : ε₃ * n ≤ 13 * ε₄ * D / (K : ℝ) ^ 2 := by
        rw [le_div_iff₀ hK2]
        have : (K : ℝ) ^ 2 * ε₃ * n ≤ ε₄ * n / 16 := by
          have := mul_le_mul_of_nonneg_right h34' hn0
          linarith
        have : ε₄ * n ≤ ε₄ * (200 * D) := mul_le_mul_of_nonneg_left hD hε₄0
        linarith
      linarith
    refine ⟨∅, fun _ => ∅, fun _ => ∅, ⟨empty_subset _, by simp, fun v => ?_,
      fun _ => empty_subset _, fun p hp => absurd hp (notMem_empty p), fun _ => Or.inl (by simp),
      by simp, fun _ => ⟨by simp, by simp, by simp, by simp⟩, by simp, fun s u v => ?_⟩⟩
    · rw [sdiff_empty]
      exact (card_filter_le _ _).trans hEr
    · simp [psAdj]
  · -- the main case
    have hPX0 : 0 ≤ PX := Nat.cast_nonneg _
    have hε₃1 : 2 * ε₃ ≤ 1 := by linarith
    have hY0 : 0 ≤ Y := by
      by_contra h
      push Not at h
      have : ε₄ * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε₄0 h.le
      linarith
    have hmax : max n PX ≤ PX / (2 * ε₃) := by
      apply max_le
      · rw [le_div_iff₀ (by positivity)]; linarith
      · rw [le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hε₃1 hPX0
        linarith
    have hcard : |(#(pairs H X' X') : ℝ) - PX / (K : ℝ) ^ 2| ≤
        9 * ε₂ * max n PX / (K : ℝ) ^ 2 := by
      have h := hS.card i j
      rw [← hX', ← hPX, ← hn_def] at h
      exact h
    have hdev : |2 * (#E : ℝ) - PX / (K : ℝ) ^ 2| ≤ ε₃ * PX / (K : ℝ) ^ 2 := by
      rw [← h2e]
      refine hcard.trans (div_le_div_of_nonneg_right ?_ hK2.le)
      calc 9 * ε₂ * max n PX ≤ 9 * ε₂ * (PX / (2 * ε₃)) :=
            mul_le_mul_of_nonneg_left hmax (by positivity)
        _ = 9 * ε₂ * PX / (2 * ε₃) := by ring
        _ ≤ ε₃ * PX := by
            rw [div_le_iff₀ (by positivity)]
            have := mul_le_mul_of_nonneg_right hε₂ hPX0
            have e1 : ε₃ * PX * (2 * ε₃) = 2 * ε₃ ^ 2 * PX := by ring
            linarith
    set W := PX / (2 * (K : ℝ) ^ 2) with hW
    have hW' : PX / (K : ℝ) ^ 2 = 2 * W := by rw [hW]; field_simp
    have hW'' : ε₃ * PX / (K : ℝ) ^ 2 = 2 * (ε₃ * W) := by rw [hW]; field_simp
    rw [hW', hW'', abs_le] at hdev
    have hW0 : 0 ≤ W := by positivity
    have he1 : (1 - ε₃) * Y ≤ #E := by
      have : (1 - ε₃) * Y ≤ (1 - ε₃) * W := mul_le_mul_of_nonneg_left hY1 (by linarith)
      have q : (1 - ε₃) * W = W - ε₃ * W := by ring
      linarith [hdev.1]
    have he2 : (#E : ℝ) ≤ (1 + 802 * ε₃) * Y := by
      have : (1 + ε₃) * W ≤ (1 + ε₃) * ((1 + 400 * ε₃) * Y) :=
        mul_le_mul_of_nonneg_left hY2 (by linarith)
      have : 0 ≤ ε₃ * (401 - 400 * ε₃) * Y := by
        apply mul_nonneg _ hY0
        apply mul_nonneg hε₃.le
        linarith
      have q1 : (1 + ε₃) * ((1 + 400 * ε₃) * Y) = Y + 401 * (ε₃ * Y) + 400 * (ε₃ * (ε₃ * Y)) := by
        ring
      have q2 : ε₃ * (401 - 400 * ε₃) * Y = 401 * (ε₃ * Y) - 400 * (ε₃ * (ε₃ * Y)) := by ring
      have q3 : (1 + 802 * ε₃) * Y = Y + 802 * (ε₃ * Y) := by ring
      have q4 : (1 + ε₃) * W = W + ε₃ * W := by ring
      linarith [hdev.2]
    have hB2 := num_B2 he1 he2 hN1 hY3 h34 hε₄ hε₃.le hY0
    have hNeR : ((L * t + ts : ℕ) : ℝ) ≤ #E := by
      have : (1 - 20 * ε₄) * Y ≤ (1 - ε₃) * Y := mul_le_mul_of_nonneg_right (by linarith) hY0
      linarith
    have hNe : L * t + ts ≤ #E := by exact_mod_cast hNeR
    set Δ₀ := ⌊((D : ℝ) / 2 + 5 * ε₁ * n) / (K : ℝ) ^ 2⌋₊ with hΔ₀
    have hx0 : 0 ≤ ((D : ℝ) / 2 + 5 * ε₁ * n) / (K : ℝ) ^ 2 := by positivity
    have hΔ0R : (Δ₀ : ℝ) ≤ ((D : ℝ) / 2 + 5 * ε₁ * n) / (K : ℝ) ^ 2 := Nat.floor_le hx0
    have hΔ : ∀ v, H.degree v ≤ Δ₀ := fun v => Nat.le_floor (hdegR v)
    have hΔk : Δ₀ ≤ 2 * t - 2 := by
      have : ((Δ₀ + 2 : ℕ) : ℝ) ≤ ((2 * t : ℕ) : ℝ) := by push_cast; linarith
      have := (Nat.cast_le (α := ℝ)).1 this
      omega
    have hrR : (r : ℝ) ≤ 13 * ε₄ * D / (K : ℝ) ^ 2 := Nat.floor_le hy0
    have hr1 : 13 * ε₄ * D / (K : ℝ) ^ 2 - 1 < r := Nat.sub_one_lt_floor _
    have hr : r ≤ Δ₀ + 1 := by
      have : (r : ℝ) < Δ₀ + 1 := lt_of_le_of_lt (hrR.trans nd4) (Nat.lt_floor_add_one _)
      exact_mod_cast this.le
    have hB1 : ((Δ₀ : ℝ) + 1) * (24 * ε₄) ≤ r := by
      have : ((Δ₀ : ℝ) + 1) * (24 * ε₄) ≤
          (((D : ℝ) / 2 + 5 * ε₁ * n) / (K : ℝ) ^ 2 + 1) * (24 * ε₄) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hbigN : (Δ₀ + 1) * (#E - (L * t + ts)) ≤ r * #E := by
      have hR : (((Δ₀ + 1) * (#E - (L * t + ts)) : ℕ) : ℝ) ≤ ((r * #E : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hNe, Nat.cast_mul]
        push_cast
        have hE0 : (0 : ℝ) ≤ #E := Nat.cast_nonneg _
        have h1 : ((Δ₀ : ℝ) + 1) * ((#E : ℝ) - ((L : ℝ) * t + ts)) ≤
            ((Δ₀ : ℝ) + 1) * (24 * ε₄ * #E) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          push_cast at hB2
          linarith
        have h2 : ((Δ₀ : ℝ) + 1) * (24 * ε₄ * #E) ≤ r * #E := by
          have := mul_le_mul_of_nonneg_right hB1 hE0
          linarith
        linarith
      exact_mod_cast hR
    have ht1 : (5 * ε₁ * n / (K : ℝ) ^ 2) + 1 ≤ t := nd2
    have hA : ∀ v, v ∉ X₀ → H.degree v ≤ t - 1 := by
      intro v hv
      by_cases hvX : v ∈ clusterUnion Xcl
      · have h1 : neighboursIn H X' v ≤ neighboursIn G (clusterUnion Xcl ∪ X₀) v := by
          calc neighboursIn H X' v ≤ neighboursIn G X' v :=
                neighboursIn_mono_graph (fun _ _ h => (bipSlice_adj.1 h).1) _ v
            _ = neighboursIn G (clusterUnion Xcl ∪ X₀) v := by rw [hX', union_comm]
        have h2 := hint v hvX
        have h3 : ε' * n ≤ 5 * ε₁ * n / (K : ℝ) ^ 2 := by
          rw [le_div_iff₀ hK2]
          have := mul_le_mul_of_nonneg_right hε' hn0
          linarith
        have h4 : ((H.degree v + 1 : ℕ) : ℝ) ≤ t := by
          rw [degree_bipSlice]
          push_cast
          have : (neighboursIn H X' v : ℝ) ≤ neighboursIn G (clusterUnion Xcl ∪ X₀) v := by
            exact_mod_cast h1
          linarith
        have h5 : H.degree v + 1 ≤ t := by exact_mod_cast h4
        omega
      · have : H.degree v = 0 := by
          rw [degree_bipSlice]
          unfold neighboursIn
          rw [card_eq_zero, filter_eq_empty_iff]
          intro w hw _
          rw [SimpleGraph.mem_neighborFinset, bipSlice_adj] at hw
          rcases mem_union.1 hw.2.1 with h | h
          · exact hv h
          · exact hvX h
        omega
    have hA₀ : ∀ v ∈ X₀, neighboursIn H X₀ v ≤ t - 1 := by
      intro v _
      have h1 : neighboursIn H X₀ v ≤ #X₀ := by
        unfold neighboursIn
        exact card_le_card fun w hw => (mem_filter.1 hw).2
      have h3 : ε * n ≤ 5 * ε₁ * n / (K : ℝ) ^ 2 := by
        rw [le_div_iff₀ hK2]
        have := mul_le_mul_of_nonneg_right hKε hn0
        have : 0 ≤ ε₁ * n := mul_nonneg hε₁0 hn0
        linarith
      have h4 : ((neighboursIn H X₀ v + 1 : ℕ) : ℝ) ≤ t := by
        push_cast
        have : (neighboursIn H X₀ v : ℝ) ≤ #X₀ := by exact_mod_cast h1
        linarith
      have h5 : neighboursIn H X₀ v + 1 ≤ t := by exact_mod_cast h4
      omega
    have ht0 : 0 < t := by omega
    obtain ⟨F, Q, P, hFE, hFc, hFr, hQF, hpart, hQ3, hP1, hP2, hP3⟩ :=
      slice_decomp_core_avg H X₀ ht0 hΔ hΔk hA hA₀ hNe hr hbigN
    obtain ⟨hsz, hszb⟩ := equitable_exact (fun s => #(Q s)) (fun a b => hQ3 a b)
      (by rw [sum_card_parts hQF hpart, hFc]) hts
    exact ⟨F, Q, P, hFE, hFc, hFr, hQF, hpart, hsz, hszb, hP1, hP2, hP3⟩

end CKLOT
