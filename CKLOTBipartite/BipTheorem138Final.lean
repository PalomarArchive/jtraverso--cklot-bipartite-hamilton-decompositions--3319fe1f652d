/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipTheorem138

/-!
# Theorem 1.3.8

`theorem138 : Theorem138`: the constants of `thm138_main` chosen explicitly from `α`:
`α₀ = min α (1/8)`, `εg = 1/10240`, `p = α₀/1000`, `ρ = α₀/2`, `η = εg² α₀/16`,
`K = 2⌈384/(εg² p)⌉ + 2`, `ε₄ = η/(1000K)`, `ε₃ = ε₄/(16000K²)`, `ε₂ = 2ε₃²/9`, `ε₁ = ε₄/1000`,
`θ = (p³ εg/32768)³`, `ε₀ = η θ p/(10⁶K²)`, `β = ε' = ε₀ ε₂² ε₄²/(10⁸K⁶)`, `t = β/32`, `εex = t²`.
-/

@[expose] public section

namespace CKLOT

universe u

set_option maxHeartbeats 4000000 in
theorem theorem138 : Theorem138.{u} := by
  intro α hα
  set α₀ := min α (1 / 8) with hα₀
  have hα₀0 : 0 < α₀ := lt_min hα (by norm_num)
  have hα₀8 : α₀ ≤ 1 / 8 := min_le_right _ _
  have hα₀α : α₀ ≤ α := min_le_left _ _
  set εg : ℝ := 1 / 10240 with hεg
  set p : ℝ := α₀ / 1000 with hp
  set ρ : ℝ := α₀ / 2 with hρ
  set η : ℝ := εg ^ 2 * α₀ / 16 with hη
  set K : ℕ := 2 * ⌈384 / (εg ^ 2 * p)⌉₊ + 2 with hK
  set θ : ℝ := (p ^ 3 * εg / 32768) ^ 3 with hθ
  set kq : ℝ := 1 / (1000 * (K : ℝ)) with hkq
  set k3 : ℝ := 1 / (16000 * (K : ℝ) ^ 2) with hk3
  set lam : ℝ := 1 / (1000000 * (K : ℝ) ^ 2) with hlam
  set kap : ℝ := 1 / (100000000 * (K : ℝ) ^ 6) with hkap
  set ε₄ : ℝ := η * kq with hε₄
  set ε₃ : ℝ := ε₄ * k3 with hε₃
  set ε₂ : ℝ := 2 * ε₃ ^ 2 / 9 with hε₂
  set ε₁ : ℝ := ε₄ / 1000 with hε₁
  set ε₀ : ℝ := η * θ * p * lam with hε₀
  set β : ℝ := ε₀ * ε₂ ^ 2 * ε₄ ^ 2 * kap with hβ
  set t : ℝ := β / 32 with ht
  set εex : ℝ := t ^ 2 with hεex
  -- basic facts
  have hK2 : 2 ≤ K := by omega
  have hKe : Even K := ⟨⌈384 / (εg ^ 2 * p)⌉₊ + 1, by omega⟩
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hK0 : (0 : ℝ) < K := by linarith
  have hεg0 : 0 < εg := by norm_num [hεg]
  have hεg1 : εg ≤ 1 := by norm_num [hεg]
  have hεg2 : εg ^ 2 ≤ 1 / 100000000 := by norm_num [hεg]
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 / 8000 := by rw [hp]; linarith
  have hη0 : 0 < η := by positivity
  have hηa : η ≤ α₀ / 1000000000 := by
    rw [hη]
    have := mul_le_mul_of_nonneg_right hεg2 hα₀0.le
    linarith
  have hη1 : η ≤ 1 / 1000000000 := by linarith
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    have b : p ^ 3 ≤ 1 := pow_le_one₀ hp0.le (by linarith)
    have c : p ^ 3 * εg ≤ 1 := mul_le_one₀ b hεg0.le hεg1
    have d : (0 : ℝ) ≤ p ^ 3 * εg := by positivity
    have a : p ^ 3 * εg / 32768 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
    exact pow_le_one₀ (by positivity) a
  have hKkq : (K : ℝ) * kq = 1 / 1000 := by rw [hkq]; field_simp
  have hKk3 : (K : ℝ) ^ 2 * k3 = 1 / 16000 := by rw [hk3]; field_simp
  have hKlam : (K : ℝ) ^ 2 * lam = 1 / 1000000 := by rw [hlam]; field_simp
  have hKkap : (K : ℝ) ^ 6 * kap = 1 / 100000000 := by rw [hkap]; field_simp
  have hkq0 : 0 < kq := by positivity
  have hk30 : 0 < k3 := by positivity
  have hlam0 : 0 < lam := by positivity
  have hkap0 : 0 < kap := by positivity
  have hpow : ∀ a b : ℕ, a ≤ b → (K : ℝ) ^ a ≤ (K : ℝ) ^ b := fun a b h => pow_le_pow_right₀ hK1 h
  have hkq1 : kq ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_right hK1 hkq0.le; linarith
  have hk31 : k3 ≤ 1 / 16000 := by
    have := mul_le_mul_of_nonneg_right (hpow 0 2 (by norm_num)) hk30.le
    rw [pow_zero, one_mul] at this; linarith
  have hKlam1 : (K : ℝ) * lam ≤ 1 / 1000000 := by
    have := mul_le_mul_of_nonneg_right (hpow 1 2 (by norm_num)) hlam0.le
    rw [pow_one] at this; linarith
  have hlam1 : lam ≤ 1 / 1000000 := by
    have := mul_le_mul_of_nonneg_right (hpow 0 2 (by norm_num)) hlam0.le
    rw [pow_zero, one_mul] at this; linarith
  have hKkapj : ∀ j ≤ 6, (K : ℝ) ^ j * kap ≤ 1 / 100000000 := fun j hj => by
    have := mul_le_mul_of_nonneg_right (hpow j 6 hj) hkap0.le; linarith
  have hkap1 : kap ≤ 1 / 100000000 := by
    have := hKkapj 0 (by norm_num); rw [pow_zero, one_mul] at this; exact this
  have hε₄0 : 0 < ε₄ := by positivity
  have hε₄1 : ε₄ ≤ η / 1000 := by
    rw [hε₄]; have := mul_le_mul_of_nonneg_left hkq1 hη0.le; linarith
  have hε₄le : ε₄ ≤ 1 := by linarith
  have hε₃0 : 0 < ε₃ := by positivity
  have hε₃1 : ε₃ ≤ ε₄ := by
    rw [hε₃]; have := mul_le_mul_of_nonneg_left hk31 hε₄0.le; linarith
  have hε₂0 : 0 < ε₂ := by positivity
  have hε₂1 : ε₂ ≤ 1 := by
    have : ε₃ ^ 2 ≤ 1 := pow_le_one₀ hε₃0.le (show ε₃ ≤ 1 by linarith)
    rw [hε₂]; linarith
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₀0 : 0 < ε₀ := by positivity
  have hθp : θ * p ≤ 1 := mul_le_one₀ hθ1 hp0.le (by linarith)
  have hηθp : η * θ * p ≤ η := by
    rw [mul_assoc]; exact mul_le_of_le_one_right hη0.le hθp
  have hηθ : η * θ ≤ 1 := mul_le_one₀ (by linarith) hθ0.le hθ1
  have hηθp' : η * θ * p ≤ p := mul_le_of_le_one_left hp0.le hηθ
  have hηp : η * p ≤ 1 := mul_le_one₀ (by linarith) hp0.le (by linarith)
  have hηθp'' : η * θ * p ≤ θ := by
    rw [show η * θ * p = θ * (η * p) by ring]; exact mul_le_of_le_one_right hθ0.le hηp
  have hε₀1 : ε₀ ≤ η / 1000000 := by
    rw [hε₀]
    have := mul_le_mul hηθp hlam1 hlam0.le hη0.le
    linarith
  have hε₀p : ε₀ ≤ p := by
    rw [hε₀]
    have := mul_le_mul hηθp' (show lam ≤ 1 by linarith) hlam0.le hp0.le
    linarith
  have hε₀le : ε₀ ≤ 1 := by linarith
  have hε₂le' : ε₂ ^ 2 ≤ 1 := pow_le_one₀ hε₂0.le hε₂1
  have hε₄sq : ε₄ ^ 2 ≤ 1 := pow_le_one₀ hε₄0.le hε₄le
  have g02 : ε₀ * ε₂ ^ 2 ≤ 1 := mul_le_one₀ hε₀le (sq_nonneg _) hε₂le'
  have g04 : ε₀ * ε₄ ^ 2 ≤ 1 := mul_le_one₀ hε₀le (sq_nonneg _) hε₄sq
  have g024 : ε₀ * ε₂ ^ 2 * ε₄ ≤ 1 := mul_le_one₀ g02 hε₄0.le hε₄le
  have g24 : ε₂ ^ 2 * ε₄ ^ 2 ≤ 1 := mul_le_one₀ hε₂le' (sq_nonneg _) hε₄sq
  have hβ0 : 0 < β := by positivity
  have hβε₀ : β ≤ ε₀ / 100000000 := by
    have e : β = ε₀ * (ε₂ ^ 2 * ε₄ ^ 2 * kap) := by rw [hβ]; ring
    have a := mul_le_mul g24 hkap1 hkap0.le zero_le_one
    have b := mul_le_mul_of_nonneg_left a hε₀0.le
    rw [e]; linarith
  have hβ1 : β ≤ 1 / 100000000 := by
    have : ε₀ / 100000000 ≤ 1 / 100000000 := by linarith
    linarith
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 1000 := by rw [ht]; linarith
  have hεex0 : 0 < εex := by positivity
  have hεext : εex ≤ t / 100 := by
    rw [hεex, sq]
    have := mul_le_mul_of_nonneg_left (show t ≤ 1 / 100 by linarith) ht0.le
    linarith
  -- the hypotheses of `thm138_main`
  have hKp : 384 ≤ εg ^ 2 * p * K := by
    have a : 384 / (εg ^ 2 * p) ≤ K := by
      have := Nat.le_ceil (384 / (εg ^ 2 * p))
      have b : ((⌈384 / (εg ^ 2 * p)⌉₊ : ℕ) : ℝ) ≤ K := by
        rw [hK]; push_cast; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ⌈384 / (εg ^ 2 * p)⌉₊)]
      linarith
    rw [div_le_iff₀ (by positivity)] at a
    linarith
  have hKε₄ : (K : ℝ) * ε₄ = η / 1000 := by
    rw [hε₄, show (K : ℝ) * (η * kq) = η * (K * kq) by ring, hKkq]; ring
  have hγ : 8 * (εex + 3 * β + β + ε₁ + 20 * K * ε₄) ≤ η := by
    have b : ε₁ ≤ η / 1000000 := by rw [hε₁]; linarith
    have c : β ≤ η / 1000000 := by linarith
    have e : 20 * (K : ℝ) * ε₄ = 20 * ((K : ℝ) * ε₄) := by ring
    rw [e, hKε₄]; linarith
  have hβ2 : 4 * (K : ℝ) ^ 2 * β ≤ ε₂ ^ 2 := by
    have e : 4 * (K : ℝ) ^ 2 * β = ε₂ ^ 2 * (4 * ((ε₀ * ε₄ ^ 2) * ((K : ℝ) ^ 2 * kap))) := by
      rw [hβ]; ring
    have f : 4 * ((ε₀ * ε₄ ^ 2) * ((K : ℝ) ^ 2 * kap)) ≤ 1 := by
      have := mul_le_mul g04 (hKkapj 2 (by norm_num)) (by positivity) zero_le_one
      linarith
    rw [e]; exact mul_le_of_le_one_right (sq_nonneg _) f
  have hε'2 : 2048 * (K : ℝ) ^ 6 * β ≤ ε₂ ^ 2 := by
    have e : 2048 * (K : ℝ) ^ 6 * β = ε₂ ^ 2 * (2048 * (ε₀ * ε₄ ^ 2) * ((K : ℝ) ^ 6 * kap)) := by
      rw [hβ]; ring
    have f : 2048 * (ε₀ * ε₄ ^ 2) * ((K : ℝ) ^ 6 * kap) ≤ 1 := by rw [hKkap]; linarith
    rw [e]; exact mul_le_of_le_one_right (sq_nonneg _) f
  have hβ1' : 8 * (K : ℝ) ^ 4 * β ≤ ε₁ ^ 2 := by
    have e : 8 * (K : ℝ) ^ 4 * β = ε₄ ^ 2 * (8 * ((ε₀ * ε₂ ^ 2) * ((K : ℝ) ^ 4 * kap))) := by
      rw [hβ]; ring
    have f : 8 * ((ε₀ * ε₂ ^ 2) * ((K : ℝ) ^ 4 * kap)) ≤ 1 / 1000000 := by
      have := mul_le_mul g02 (hKkapj 4 (by norm_num)) (by positivity) zero_le_one
      linarith
    rw [e, hε₁]
    calc ε₄ ^ 2 * (8 * ((ε₀ * ε₂ ^ 2) * ((K : ℝ) ^ 4 * kap))) ≤ ε₄ ^ 2 * (1 / 1000000) :=
          mul_le_mul_of_nonneg_left f (sq_nonneg _)
      _ = (ε₄ / 1000) ^ 2 := by ring
  have hβ1'' : (K : ℝ) ^ 2 * β ≤ ε₁ := by
    have e : (K : ℝ) ^ 2 * β = ε₄ * ((ε₀ * ε₂ ^ 2 * ε₄) * ((K : ℝ) ^ 2 * kap)) := by
      rw [hβ]; ring
    have f : (ε₀ * ε₂ ^ 2 * ε₄) * ((K : ℝ) ^ 2 * kap) ≤ 1 / 1000 := by
      have := mul_le_mul g024 (hKkapj 2 (by norm_num)) (by positivity) zero_le_one
      linarith
    rw [e, hε₁]
    calc ε₄ * ((ε₀ * ε₂ ^ 2 * ε₄) * ((K : ℝ) ^ 2 * kap)) ≤ ε₄ * (1 / 1000) :=
          mul_le_mul_of_nonneg_left f hε₄0.le
      _ = ε₄ / 1000 := by ring
  have hβ4 : 400000 * K * β ≤ ε₄ := by
    have e : 400000 * (K : ℝ) * β =
        ε₄ * (400000 * ((ε₀ * ε₂ ^ 2 * ε₄) * ((K : ℝ) ^ 1 * kap))) := by
      rw [hβ]; ring
    have f : 400000 * ((ε₀ * ε₂ ^ 2 * ε₄) * ((K : ℝ) ^ 1 * kap)) ≤ 1 := by
      have := mul_le_mul g024 (hKkapj 1 (by norm_num)) (by positivity) zero_le_one
      linarith
    rw [e]; exact mul_le_of_le_one_right hε₄0.le f
  have hβ4' : 6400 * (K : ℝ) ^ 6 * β < ε₄ ^ 2 := by
    have e : 6400 * (K : ℝ) ^ 6 * β = ε₄ ^ 2 * (6400 * (ε₀ * ε₂ ^ 2) * ((K : ℝ) ^ 6 * kap)) := by
      rw [hβ]; ring
    have f : 6400 * (ε₀ * ε₂ ^ 2) * ((K : ℝ) ^ 6 * kap) < 1 := by rw [hKkap]; linarith
    rw [e]; exact mul_lt_of_lt_one_right (by positivity) f
  have hβε₄ : β / ε₄ ≤ ε₄ / 100000000 := by
    rw [div_le_iff₀ hε₄0]
    have e : β = ε₄ ^ 2 * (ε₀ * ε₂ ^ 2 * kap) := by rw [hβ]; ring
    have g := mul_le_mul g02 hkap1 hkap0.le zero_le_one
    rw [e]
    calc ε₄ ^ 2 * (ε₀ * ε₂ ^ 2 * kap) ≤ ε₄ ^ 2 * (1 * (1 / 100000000)) :=
          mul_le_mul_of_nonneg_left g (sq_nonneg _)
      _ = ε₄ / 100000000 * ε₄ := by ring
  have hβle4 : β ≤ ε₄ / 100000000 := by
    have e : β = ε₄ * ((ε₀ * ε₂ ^ 2 * ε₄) * kap) := by rw [hβ]; ring
    have g := mul_le_mul g024 hkap1 hkap0.le zero_le_one
    rw [e]
    calc ε₄ * ((ε₀ * ε₂ ^ 2 * ε₄) * kap) ≤ ε₄ * (1 * (1 / 100000000)) :=
          mul_le_mul_of_nonneg_left g hε₄0.le
      _ = ε₄ / 100000000 := by ring
  have hnumc : 40 * β / ε₄ + 2 * β + 4 * β ≤ ε₄ / 100 := by
    have e : 40 * β / ε₄ = 40 * (β / ε₄) := by ring
    rw [e]; linarith
  have hQc : 80 * β / ε₄ + β ≤ 1 / 640 := by
    have e : 80 * β / ε₄ = 80 * (β / ε₄) := by ring
    rw [e]; linarith
  have h0β : 803 * β ≤ ε₀ := by linarith
  have hε₀K : (K : ℝ) * ε₀ ≤ η * θ * p / 1000000 := by
    have e : (K : ℝ) * ε₀ = η * θ * p * ((K : ℝ) * lam) := by rw [hε₀]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hKlam1 (show 0 ≤ η * θ * p by positivity)
    linarith
  have hε₀K2 : (K : ℝ) ^ 2 * ε₀ = η * θ * p / 1000000 := by
    rw [hε₀, show (K : ℝ) ^ 2 * (η * θ * p * lam) = η * θ * p * ((K : ℝ) ^ 2 * lam) by ring,
      hKlam]; ring
  have hU : 32 * K * (β + β + 6 * ε₀) ≤ η := by
    have a : (K : ℝ) * β ≤ (K : ℝ) * ε₀ := mul_le_mul_of_nonneg_left (by linarith) hK0.le
    have e : 32 * (K : ℝ) * (β + β + 6 * ε₀) = 64 * ((K : ℝ) * β) + 192 * ((K : ℝ) * ε₀) := by
      ring
    rw [e]; linarith
  have hb1 : 1024 * (K : ℝ) ^ 2 * ε₀ < η := by
    rw [mul_assoc, hε₀K2]; linarith
  have hb2 : 256 * K * ε₀ ≤ 1 := by
    rw [mul_assoc]; linarith
  have he₀c : 512 * K * ε₀ ≤ p := by
    rw [mul_assoc]; linarith
  have hℓc : 16 * K * ε₀ ≤ (p ^ 3 * εg / 32768) ^ 3 := by
    rw [← hθ, mul_assoc]; linarith
  obtain ⟨n₀, hn₀⟩ := thm138_main.{u} α₀ hα₀0 hα₀8 K hK2 hKe p εg η ρ β β t εex ε₁ ε₂ ε₃ ε₄ ε₀
    hp0 (by linarith) hεg0 (le_refl _) hη0.le
    (by rw [hη]; have := mul_le_mul_of_nonneg_left (show α₀ ≤ 1 by linarith) (sq_nonneg εg)
        linarith)
    (by rw [hρ, hp]; linarith) (by rw [hρ]; linarith) (by rw [hρ]; linarith) hKp hε₄0
    (by linarith) hγ hε₃0
    (by rw [hε₃]
        have := mul_le_mul_of_nonneg_left hk31 hε₄0.le
        linarith)
    (by rw [hε₃, show 16 * (K : ℝ) ^ 2 * (ε₄ * k3) = 16 * ε₄ * ((K : ℝ) ^ 2 * k3) by ring, hKk3]
        linarith)
    hε₂0 hε₂1 (by rw [hε₂]; linarith) hε₁0 (by rw [hε₁]; linarith) (by rw [hε₁]; linarith)
    hβ0 hβ0.le hβ2 hε'2 hβ1' hβ1'' (by linarith) hβ4 hβ4' hnumc hQc h0β hU hb1 hb2 he₀c hℓc
    ht0 ht1 hεex0.le (le_refl _) (by rw [ht]; linarith)
    (by rw [ht] at hεext ⊢; linarith) (by linarith) (by linarith) (by linarith)
    (by have := mul_le_mul_of_nonneg_left (show β ≤ 1 / 2 by linarith) hα₀0.le
        linarith)
  refine ⟨εex, hεex0, n₀, ?_⟩
  intro V _ _ F G _ _ D hn hFb hFδ hGF hreg hD1 hD2 hDe
  refine hn₀ F G D hn hFb hFδ hGF hreg hD1 (hD2.trans ?_) hDe
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end CKLOT
