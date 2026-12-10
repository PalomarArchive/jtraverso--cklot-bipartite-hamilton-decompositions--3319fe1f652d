/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Numerical inequalities for Theorem 1.3.8

Real-arithmetic steps used in `thm138_main`: the conditions of Cor 4.3.10 involving `t`, `k`
(`num_tsplit`, `num_hnum`, `num_hQ`) and the balancing condition of Lemma 4.6.1 (`num_bal`).
-/

@[expose] public section

namespace CKLOT

theorem num_tsplit (β n D1 ε₄ ε₄a P tK : ℝ) (hβ : 0 < β) (hn : 0 < n) (hP : 0 < P)
    (htK : 0 ≤ tK) (hD : 2 * P ^ 2 * tK ≤ D1) (hD1 : n / 200 ≤ D1) (hε : 0 < ε₄)
    (hεa : ε₄ ≤ ε₄a) (h : 6400 * P ^ 3 * β < ε₄ ^ 2) :
    4 * (β * n) * (P * tK) < (ε₄a * D1 / (4 * P ^ 2)) ^ 2 := by
  have hD1p : 0 < D1 := lt_of_lt_of_le (by positivity) hD1
  have e1 : 32 * P ^ 3 * β * n < ε₄ ^ 2 * D1 := by
    have k := mul_lt_mul_of_pos_right h (show (0 : ℝ) < n / 200 by positivity)
    have k2 : ε₄ ^ 2 * (n / 200) ≤ ε₄ ^ 2 * D1 := mul_le_mul_of_nonneg_left hD1 (by positivity)
    calc 32 * P ^ 3 * β * n = 6400 * P ^ 3 * β * (n / 200) := by ring
      _ < ε₄ ^ 2 * (n / 200) := k
      _ ≤ ε₄ ^ 2 * D1 := k2
  have e2 : ε₄ ^ 2 * D1 ≤ ε₄a ^ 2 * D1 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le hεa 2) hD1p.le
  rw [div_pow, lt_div_iff₀ (by positivity)]
  calc 4 * (β * n) * (P * tK) * (4 * P ^ 2) ^ 2 = (32 * P ^ 3 * β * n) * (2 * P ^ 2 * tK) := by
        ring
    _ ≤ (32 * P ^ 3 * β * n) * D1 := mul_le_mul_of_nonneg_left hD (by positivity)
    _ < ε₄ ^ 2 * D1 * D1 := mul_lt_mul_of_pos_right e1 hD1p
    _ ≤ ε₄a ^ 2 * D1 * D1 := mul_le_mul_of_nonneg_right e2 hD1p.le
    _ = (ε₄a * D1) ^ 2 := by ring

theorem num_k_lo (n D1 ε₄ ε₄a k : ℝ) (hn : 0 < n) (hε : 0 < ε₄) (hεa : ε₄ ≤ ε₄a)
    (hD1 : n / 200 ≤ D1) (hk : k = 10 * ε₄a * D1) : ε₄ * n / 20 ≤ k := by
  have hD1p : 0 < D1 := lt_of_lt_of_le (by positivity) hD1
  have a1 : ε₄ * D1 ≤ ε₄a * D1 := mul_le_mul_of_nonneg_right hεa hD1p.le
  have a2 : ε₄ * (n / 200) ≤ ε₄ * D1 := mul_le_mul_of_nonneg_left hD1 hε.le
  rw [hk]; linarith

theorem num_div_k (β n ε₄ k : ℝ) (hβ : 0 ≤ β) (hn : 0 < n) (hε : 0 < ε₄)
    (hk0 : ε₄ * n / 20 ≤ k) : β * n ^ 2 / k ≤ 20 * β * n / ε₄ := by
  have hkp : 0 < k := lt_of_lt_of_le (by positivity) hk0
  rw [div_le_div_iff₀ hkp hε]
  have := mul_le_mul_of_nonneg_left hk0 (show 0 ≤ 20 * β * n by positivity)
  nlinarith [this]

theorem num_hnum (β ε' n D1 ε₄ ε₄a k : ℝ) (hβ : 0 ≤ β) (hε'0 : 0 ≤ ε') (hn : 0 < n)
    (hε : 0 < ε₄) (hεa : ε₄ ≤ ε₄a) (hD1 : n / 200 ≤ D1) (hk : k = 10 * ε₄a * D1)
    (hc : 40 * β / ε₄ + 2 * ε' + 4 * β ≤ ε₄ / 100) (hn2 : 200 ≤ ε₄ * n) :
    2 * (β * n ^ 2 / k + 1) + 2 * ε' * n + 4 * β * n + 13 * ε₄a * D1 < 2 * k := by
  have hD1p : 0 < D1 := lt_of_lt_of_le (by positivity) hD1
  have hk0 := num_k_lo n D1 ε₄ ε₄a k hn hε hεa hD1 hk
  have hq := num_div_k β n ε₄ k hβ hn hε hk0
  have hc' := mul_le_mul_of_nonneg_right hc hn.le
  have a1 : ε₄ * D1 ≤ ε₄a * D1 := mul_le_mul_of_nonneg_right hεa hD1p.le
  have a2 : ε₄ * (n / 200) ≤ ε₄ * D1 := mul_le_mul_of_nonneg_left hD1 hε.le
  have e : (40 * β / ε₄ + 2 * ε' + 4 * β) * n = 2 * (20 * β * n / ε₄) + 2 * ε' * n + 4 * β * n := by
    field_simp; ring
  rw [hk] at hq ⊢
  nlinarith

theorem num_hQ (β n ε₄ k A : ℝ) (hβ : 0 ≤ β) (hn : 0 < n) (hε : 0 < ε₄)
    (hk0 : ε₄ * n / 20 ≤ k) (hc : 80 * β / ε₄ + β ≤ 1 / 640) (hn2 : 2560 ≤ n) (hA : n / 4 ≤ A) :
    4 * (β * n ^ 2 / k + 1) + β * n ≤ 1 / 80 * A := by
  have hq := num_div_k β n ε₄ k hβ hn hε hk0
  have hc' := mul_le_mul_of_nonneg_right hc hn.le
  have e : (80 * β / ε₄ + β) * n = 4 * (20 * β * n / ε₄) + β * n := by field_simp; ring
  nlinarith

/-- The balancing condition `2r·8ℓ + 2·2Q·2ℓ < rm` of Lemma 4.6.1. -/
theorem num_bal (r m ℓ Q n K ε₀ η : ℝ) (hn : 0 < n) (hK : 0 < K) (hε₀ : 0 ≤ ε₀)
    (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 2 * ε₀ * n) (hQ0 : 0 ≤ Q) (hQ : Q ≤ n / 4) (hm : n / (4 * K) ≤ m)
    (hr : η * m / 8 ≤ r) (hb1 : 1024 * K ^ 2 * ε₀ < η) (hb2 : 256 * K * ε₀ ≤ 1) :
    2 * r * (4 * (2 * ℓ)) + 2 * (2 * Q * (2 * ℓ)) < r * m := by
  have hη : 0 < η := lt_of_le_of_lt (by positivity) hb1
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  -- `32 ε₀ n ≤ m / 2`
  have a1 : 32 * ε₀ * n ≤ m / 2 := by
    have : n / (4 * K) * (256 * K * ε₀) ≤ m * 1 :=
      mul_le_mul hm hb2 (by positivity) hm0.le
    have e : n / (4 * K) * (256 * K * ε₀) = 64 * ε₀ * n := by field_simp; ring
    linarith
  have a2 : 16 * r * ℓ ≤ r * m / 2 := by
    have := mul_le_mul_of_nonneg_left hℓ (show 0 ≤ 16 * r by positivity)
    nlinarith
  -- `8 Q ℓ ≤ 4 ε₀ n² < r m / 2`
  have a3 : 8 * Q * ℓ ≤ 4 * ε₀ * n ^ 2 := by
    have := mul_le_mul hQ hℓ hℓ0 (by positivity)
    nlinarith
  have a4 : η * n ^ 2 / (256 * K ^ 2) ≤ r * m / 2 := by
    have k1 : η * m / 8 * m ≤ r * m := mul_le_mul_of_nonneg_right hr hm0.le
    have k2 : n / (4 * K) * (n / (4 * K)) ≤ m * m := mul_le_mul hm hm (by positivity) hm0.le
    have e : η * n ^ 2 / (256 * K ^ 2) = η / 16 * (n / (4 * K) * (n / (4 * K))) := by
      field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left k2 (show 0 ≤ η / 16 by positivity)
    nlinarith
  have a5 : 4 * ε₀ * n ^ 2 < η * n ^ 2 / (256 * K ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have := mul_lt_mul_of_pos_right hb1 (show 0 < n ^ 2 by positivity)
    nlinarith
  nlinarith

end CKLOT
