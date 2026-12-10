/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.RegularBipartite

/-!
# Cyclic systems in the bipartite case (CKLOT, Lemma 5.5.2)

The memoir omits the proof of Lemma 5.5.2 ("almost the same as Lemma 5.3.2", with the
Auerbach–Laskar decomposition of `K_{K,K}` in place of Walecki's). We use the explicit Hamilton
decomposition of `K_{K,K}` (`K` even) into the `K/2` cycles

  `C_j : A_0 → B_{2j} → A_1 → B_{1+2j} → ⋯ → A_{K-1} → B_{K-1+2j} → A_0`   (indices mod `K`),

recorded by the label `cycLab K j t` of position `t < 2K` (`inl i` = `A_i`, `inr l` = `B_l`). The
pair `A_a B_b` is an arc of `C_j` iff `b ≡ a + 2j`, the pair `B_b A_a` iff `a + 2j ≡ b + 1`
(mod `K`); since `K` is even, every pair of clusters is used by exactly one `C_j`, in exactly one
direction (`arc_AB_unique`, `arc_BA_unique`, `arc_AB_BA`).

Reserves (memoir (a5), in the weaker form needed by our greedy version of Lemma 5.5.3, see G-B20):
`exists_bip_reserves` gives, for every pair `(A_a, B_b)`, two disjoint `r`-regular sets of pairs of
`R` (Lemma 5.1.1 applied twice). `card_resRel_A/B`: a vertex has exactly `r` reserve neighbours in
every cluster on the other side; `exists_avail_pair`: a regular reserve always has a pair avoiding
a few vertices and a few used pairs (in both orientations).
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

/-! ### The cycles `C_j` -/

/-- The cluster at position `t` of the cycle `C_j` (`inl i` = `A_i`, `inr l` = `B_l`). -/
def cycLab (K j : ℕ) (t : Fin (2 * K)) : Fin K ⊕ Fin K :=
  if (t : ℕ) % 2 = 0 then Sum.inl ⟨(t : ℕ) / 2, by have := t.2; omega⟩
  else Sum.inr ⟨((t : ℕ) / 2 + 2 * j) % K, Nat.mod_lt _ (by have := t.2; omega)⟩

theorem cycLab_inl {K j : ℕ} {t : Fin (2 * K)} {a : Fin K} :
    cycLab K j t = Sum.inl a ↔ (t : ℕ) = 2 * a := by
  unfold cycLab
  split_ifs with h
  · simp only [Sum.inl.injEq, Fin.ext_iff]
    omega
  · simp only [reduceCtorEq, false_iff]
    omega

theorem cycLab_inr {K j : ℕ} {t : Fin (2 * K)} {b : Fin K} :
    cycLab K j t = Sum.inr b ↔ (t : ℕ) % 2 = 1 ∧ ((t : ℕ) / 2 + 2 * j) % K = b := by
  unfold cycLab
  split_ifs with h
  · simp only [reduceCtorEq, false_iff, not_and]
    omega
  · simp only [Sum.inr.injEq, Fin.ext_iff]
    omega

theorem mod_cancel_of_lt {K x y c : ℕ} (hx : x < K) (hy : y < K) (h : (x + c) % K = (y + c) % K) :
    x = y := by
  have h1 : x ≡ y [MOD K] := Nat.ModEq.add_right_cancel' c h
  unfold Nat.ModEq at h1
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1

theorem cycLab_injective (K j : ℕ) : Function.Injective (cycLab K j) := by
  intro t t' h
  have ht := t.2
  have ht' := t'.2
  rcases Nat.mod_two_eq_zero_or_one (t : ℕ) with h0 | h0
  · have e : cycLab K j t = Sum.inl ⟨(t : ℕ) / 2, by omega⟩ := cycLab_inl.2 (by simp; omega)
    rw [e] at h
    have := cycLab_inl.1 h.symm
    simp at this
    exact Fin.ext (by omega)
  · obtain ⟨b, hb⟩ : ∃ b, cycLab K j t = Sum.inr b :=
      ⟨⟨_, Nat.mod_lt ((t : ℕ) / 2 + 2 * j) (by omega)⟩, cycLab_inr.2 ⟨h0, rfl⟩⟩
    rw [hb] at h
    obtain ⟨h1, h2⟩ := cycLab_inr.1 hb
    obtain ⟨h1', h2'⟩ := cycLab_inr.1 h.symm
    have := mod_cancel_of_lt (c := 2 * j) (x := (t : ℕ) / 2) (y := (t' : ℕ) / 2) (K := K)
      (by omega) (by omega) (h2.trans h2'.symm)
    exact Fin.ext (by omega)

theorem cycLab_bijective (K j : ℕ) : Function.Bijective (cycLab K j) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨cycLab_injective K j, by simp; ring⟩

theorem cycLab_surjective (K j : ℕ) (l : Fin K ⊕ Fin K) : ∃ t, cycLab K j t = l :=
  (cycLab_bijective K j).2 l

theorem val_finRotate_two_mul {K : ℕ} (t : Fin (2 * K)) :
    ((finRotate (2 * K) t : Fin (2 * K)) : ℕ) = ((t : ℕ) + 1) % (2 * K) := by
  have ht := t.2
  obtain ⟨n, hn⟩ : ∃ n, 2 * K = n + 1 := ⟨2 * K - 1, by omega⟩
  have key : ∀ (n : ℕ) (s : Fin (n + 1)), ((finRotate (n + 1) s : Fin (n + 1)) : ℕ) =
      ((s : ℕ) + 1) % (n + 1) := by
    intro n s
    rw [finRotate_apply, Fin.val_add_one]
    split_ifs with h
    · rw [h]; simp
    · have : (s : ℕ) ≠ n := fun e => h (Fin.ext (by simp [e]))
      rw [Nat.mod_eq_of_lt (by omega)]
  revert t
  rw [hn]
  intro t _
  exact key n t

/-- After `A_a` comes `B_{a + 2j}`. -/
theorem cycLab_succ_of_inl {K j : ℕ} {t : Fin (2 * K)} {a : Fin K} (h : cycLab K j t = Sum.inl a) :
    cycLab K j (finRotate (2 * K) t) = Sum.inr ⟨((a : ℕ) + 2 * j) % K, Nat.mod_lt _ (by have := a.2; omega)⟩ := by
  have ht := cycLab_inl.1 h
  have ha := a.2
  have hr := val_finRotate_two_mul t
  rw [Nat.mod_eq_of_lt (by omega)] at hr
  exact cycLab_inr.2 ⟨by omega, by rw [hr]; congr 1; omega⟩

/-- After `B_b` comes `A_a` with `a + 2j ≡ b + 1`. -/
theorem cycLab_succ_of_inr {K j : ℕ} {t : Fin (2 * K)} {b : Fin K} (h : cycLab K j t = Sum.inr b) :
    ∃ a : Fin K, cycLab K j (finRotate (2 * K) t) = Sum.inl a ∧
      ((a : ℕ) + 2 * j) % K = ((b : ℕ) + 1) % K := by
  obtain ⟨h1, h2⟩ := cycLab_inr.1 h
  have ht := t.2
  have hr := val_finRotate_two_mul t
  by_cases hlast : (t : ℕ) + 1 = 2 * K
  · refine ⟨⟨0, by omega⟩, cycLab_inl.2 (by rw [hr, hlast]; simp), ?_⟩
    simp only
    rw [← h2]
    have e : (t : ℕ) / 2 = K - 1 := by omega
    rw [e, Nat.mod_add_mod, show K - 1 + 2 * j + 1 = 2 * j + K by omega, Nat.add_mod_right,
      zero_add]
  · rw [Nat.mod_eq_of_lt (by omega)] at hr
    refine ⟨⟨(t : ℕ) / 2 + 1, by omega⟩, cycLab_inl.2 (by rw [hr]; simp; omega), ?_⟩
    simp only
    rw [← h2, Nat.mod_add_mod]
    congr 1
    omega

/-- Consecutive positions of `C_j` lie on opposite sides. -/
theorem cycLab_succ_side {K j : ℕ} (t : Fin (2 * K)) :
    (∃ a, cycLab K j t = Sum.inl a) ↔ ∃ b, cycLab K j (finRotate (2 * K) t) = Sum.inr b := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, cycLab_succ_of_inl ha⟩
  · rintro ⟨b, hb⟩
    rcases h : cycLab K j t with a | b'
    · exact ⟨a, rfl⟩
    · obtain ⟨a, ha, -⟩ := cycLab_succ_of_inr h
      rw [ha] at hb
      exact absurd hb (by simp)

/-- `C_j` has an arc from cluster `l₁` to cluster `l₂`. -/
def IsCArc (K j : ℕ) (l₁ l₂ : Fin K ⊕ Fin K) : Prop :=
  ∃ t, cycLab K j t = l₁ ∧ cycLab K j (finRotate (2 * K) t) = l₂

theorem isCArc_AB {K j : ℕ} {a b : Fin K} (h : IsCArc K j (Sum.inl a) (Sum.inr b)) :
    (b : ℕ) = ((a : ℕ) + 2 * j) % K := by
  obtain ⟨t, h1, h2⟩ := h
  rw [cycLab_succ_of_inl h1] at h2
  simp only [Sum.inr.injEq] at h2
  rw [← h2]

theorem isCArc_BA {K j : ℕ} {a b : Fin K} (h : IsCArc K j (Sum.inr b) (Sum.inl a)) :
    ((a : ℕ) + 2 * j) % K = ((b : ℕ) + 1) % K := by
  obtain ⟨t, h1, h2⟩ := h
  obtain ⟨a', ha', he⟩ := cycLab_succ_of_inr h1
  rw [ha'] at h2
  simp only [Sum.inl.injEq] at h2
  rw [← h2]
  exact he

theorem isCArc_side {K j : ℕ} {l₁ l₂ : Fin K ⊕ Fin K} (h : IsCArc K j l₁ l₂) :
    (∃ a b, l₁ = Sum.inl a ∧ l₂ = Sum.inr b) ∨ (∃ a b, l₁ = Sum.inr b ∧ l₂ = Sum.inl a) := by
  obtain ⟨t, h1, h2⟩ := h
  rcases e : cycLab K j t with a | b
  · left
    rw [e] at h1
    rw [cycLab_succ_of_inl e] at h2
    exact ⟨a, _, h1.symm, h2.symm⟩
  · right
    obtain ⟨a, ha, -⟩ := cycLab_succ_of_inr e
    rw [e] at h1
    rw [ha] at h2
    exact ⟨a, b, h1.symm, h2.symm⟩

/-- Every pair `A_a B_b` is an arc of at most one `C_j` (`2j < K`). -/
theorem arc_AB_unique {K j j' : ℕ} (hj : 2 * j < K) (hj' : 2 * j' < K) {a b : Fin K}
    (h : IsCArc K j (Sum.inl a) (Sum.inr b)) (h' : IsCArc K j' (Sum.inl a) (Sum.inr b)) :
    j = j' := by
  have e1 := isCArc_AB h
  have e2 := isCArc_AB h'
  have : ((2 * j) + a) % K = ((2 * j') + a) % K := by
    rw [add_comm, add_comm (2 * j')]; omega
  have := mod_cancel_of_lt hj hj' this
  omega

/-- Every pair `B_b A_a` is an arc of at most one `C_j` (`2j < K`). -/
theorem arc_BA_unique {K j j' : ℕ} (hj : 2 * j < K) (hj' : 2 * j' < K) {a b : Fin K}
    (h : IsCArc K j (Sum.inr b) (Sum.inl a)) (h' : IsCArc K j' (Sum.inr b) (Sum.inl a)) :
    j = j' := by
  have e1 := isCArc_BA h
  have e2 := isCArc_BA h'
  have : ((2 * j) + a) % K = ((2 * j') + a) % K := by
    rw [add_comm, add_comm (2 * j'), e1, e2]
  have := mod_cancel_of_lt hj hj' this
  omega

/-- No pair of clusters is used by two cycles in opposite directions (`K` even). -/
theorem arc_AB_BA {K j j' : ℕ} (hK : Even K) {a b : Fin K}
    (h : IsCArc K j (Sum.inl a) (Sum.inr b)) (h' : IsCArc K j' (Sum.inr b) (Sum.inl a)) : False := by
  have e1 := isCArc_AB h
  have e2 := isCArc_BA h'
  obtain ⟨k, hk⟩ := hK
  have h2 : (2 : ℕ) ∣ K := ⟨k, by omega⟩
  have m1 : ∀ x, x % K % 2 = x % 2 := fun x => Nat.mod_mod_of_dvd x h2
  have f1 : ((a : ℕ) + 2 * j') % K % 2 = ((b : ℕ) + 1) % K % 2 := by rw [e2]
  rw [m1, m1] at f1
  have f2 : (b : ℕ) % 2 = ((a : ℕ) + 2 * j) % 2 := by rw [e1, m1]
  omega

/-! ### Reserves -/

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem card_filter_snd_le_of_regular {E : Finset (V × V)} {U W : Finset V} {r : ℕ}
    (hE : ∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ W) (hW : ∀ w ∈ W, #(E.filter (·.2 = w)) = r) (v : V) :
    #(E.filter (·.2 = v)) ≤ r := by
  by_cases hv : v ∈ W
  · exact (hW v hv).le
  · have : E.filter (·.2 = v) = ∅ :=
      filter_eq_empty_iff.2 fun p hp hpv => hv (by rw [← hpv]; exact (hE p hp).2)
    rw [this]; simp

omit [Fintype V] in
theorem card_filter_fst_le_of_regular {E : Finset (V × V)} {U W : Finset V} {r : ℕ}
    (hE : ∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ W) (hU : ∀ u ∈ U, #(E.filter (·.1 = u)) = r) (v : V) :
    #(E.filter (·.1 = v)) ≤ r := by
  by_cases hv : v ∈ U
  · exact (hU v hv).le
  · have : E.filter (·.1 = v) = ∅ :=
      filter_eq_empty_iff.2 fun p hp hpv => hv (by rw [← hpv]; exact (hE p hp).1)
    rw [this]; simp

omit [Fintype V] in
/-- An `r`-regular set of pairs from `U` (`|U| = m`) has `r m` pairs. -/
theorem card_of_regular {E : Finset (V × V)} {U W : Finset V} {m r : ℕ} (hUm : #U = m)
    (hE : ∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ W) (hU : ∀ u ∈ U, #(E.filter (·.1 = u)) = r) :
    #E = r * m := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := U) (fun p hp => (hE p hp).1)]
  rw [sum_congr rfl hU, sum_const, smul_eq_mul, hUm, mul_comm]

omit [Fintype V] in
/-- **An available reserve pair.** In an `r`-regular set of pairs with `r m` elements, some pair
avoids `w` given vertices and `u` given pairs (in both orientations), if `2 r w + 2 u < r m`. -/
theorem exists_avail_pair {E : Finset (V × V)} {U W : Finset V} {m r : ℕ} (hUm : #U = m)
    (hE : ∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ W) (hU : ∀ u ∈ U, #(E.filter (·.1 = u)) = r)
    (hW : ∀ w ∈ W, #(E.filter (·.2 = w)) = r) {w u : ℕ} (hnum : 2 * r * w + 2 * u < r * m)
    (Wv : Finset V) (hWv : #Wv ≤ w) (Up : Finset (V × V)) (hUp : #Up ≤ u) :
    ∃ p ∈ E, p.1 ∉ Wv ∧ p.2 ∉ Wv ∧ p ∉ Up ∧ p.swap ∉ Up := by
  by_contra hno
  push Not at hno
  have hsub : E ⊆ (Wv.biUnion fun v => E.filter (·.1 = v)) ∪
      (Wv.biUnion fun v => E.filter (·.2 = v)) ∪ Up ∪ Up.image Prod.swap := by
    intro p hp
    by_cases h1 : p.1 ∈ Wv
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_biUnion.2 ⟨p.1, h1, mem_filter.2 ⟨hp, rfl⟩⟩)))
    by_cases h2 : p.2 ∈ Wv
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_biUnion.2 ⟨p.2, h2, mem_filter.2 ⟨hp, rfl⟩⟩)))
    by_cases h3 : p ∈ Up
    · exact mem_union_left _ (mem_union_right _ h3)
    · have h4 := hno p hp h1 h2 h3
      exact mem_union_right _ (mem_image.2 ⟨p.swap, h4, by simp⟩)
  have c1 : #(Wv.biUnion fun v => E.filter (·.1 = v)) ≤ r * w := by
    refine card_biUnion_le.trans ?_
    calc ∑ v ∈ Wv, #(E.filter (·.1 = v)) ≤ ∑ _v ∈ Wv, r :=
          sum_le_sum fun v _ => card_filter_fst_le_of_regular hE hU v
      _ = #Wv * r := by rw [sum_const, smul_eq_mul]
      _ ≤ r * w := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hWv
  have c2 : #(Wv.biUnion fun v => E.filter (·.2 = v)) ≤ r * w := by
    refine card_biUnion_le.trans ?_
    calc ∑ v ∈ Wv, #(E.filter (·.2 = v)) ≤ ∑ _v ∈ Wv, r :=
          sum_le_sum fun v _ => card_filter_snd_le_of_regular hE hW v
      _ = #Wv * r := by rw [sum_const, smul_eq_mul]
      _ ≤ r * w := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hWv
  have c3 : #(Up.image Prod.swap) ≤ u := card_image_le.trans hUp
  have := card_le_card hsub
  have c4 := card_union_le ((Wv.biUnion fun v => E.filter (·.1 = v)) ∪
      (Wv.biUnion fun v => E.filter (·.2 = v)) ∪ Up) (Up.image Prod.swap)
  have c5 := card_union_le ((Wv.biUnion fun v => E.filter (·.1 = v)) ∪
      (Wv.biUnion fun v => E.filter (·.2 = v))) Up
  have c6 := card_union_le (Wv.biUnion fun v => E.filter (·.1 = v))
      (Wv.biUnion fun v => E.filter (·.2 = v))
  rw [card_of_regular hUm hE hU] at this
  have : 2 * r * w = r * w + r * w := by ring
  omega

/-- **Reserves** (Lemma 5.5.2 (a5), degree form): two disjoint `r`-regular sets of `R`-pairs
between every `A_a` and `B_b`. -/
theorem exists_bip_reserves {K m r δ : ℕ} (R : V → V → Prop) (Acl Bcl : Fin K → Finset V)
    (hA : ∀ i, #(Acl i) = m) (hB : ∀ i, #(Bcl i) = m)
    (hδA : ∀ a b, ∀ u ∈ Acl a, δ ≤ #((Bcl b).filter (R u ·)))
    (hδB : ∀ a b, ∀ w ∈ Bcl b, δ ≤ #((Acl a).filter (R · w)))
    (hsmall : m + 4 * r ≤ 2 * δ) :
    ∃ E1 E2 : Fin K → Fin K → Finset (V × V),
      (∀ a b, ∀ p ∈ E1 a b, p.1 ∈ Acl a ∧ p.2 ∈ Bcl b ∧ R p.1 p.2) ∧
      (∀ a b, ∀ p ∈ E2 a b, p.1 ∈ Acl a ∧ p.2 ∈ Bcl b ∧ R p.1 p.2) ∧
      (∀ a b, ∀ u ∈ Acl a, #((E1 a b).filter (·.1 = u)) = r) ∧
      (∀ a b, ∀ w ∈ Bcl b, #((E1 a b).filter (·.2 = w)) = r) ∧
      (∀ a b, ∀ u ∈ Acl a, #((E2 a b).filter (·.1 = u)) = r) ∧
      (∀ a b, ∀ w ∈ Bcl b, #((E2 a b).filter (·.2 = w)) = r) ∧
      (∀ a b, Disjoint (E1 a b) (E2 a b)) := by
  have key : ∀ a b, ∃ E1 E2 : Finset (V × V),
      (∀ p ∈ E1, p.1 ∈ Acl a ∧ p.2 ∈ Bcl b ∧ R p.1 p.2) ∧
      (∀ p ∈ E2, p.1 ∈ Acl a ∧ p.2 ∈ Bcl b ∧ R p.1 p.2) ∧
      (∀ u ∈ Acl a, #(E1.filter (·.1 = u)) = r) ∧ (∀ w ∈ Bcl b, #(E1.filter (·.2 = w)) = r) ∧
      (∀ u ∈ Acl a, #(E2.filter (·.1 = u)) = r) ∧ (∀ w ∈ Bcl b, #(E2.filter (·.2 = w)) = r) ∧
      Disjoint E1 E2 := by
    intro a b
    obtain ⟨E1, h1, h1U, h1W⟩ := exists_regular_bipartite_small (r := r) R (hA a) (hB b)
      (fun u hu => hδA a b u hu) (fun w hw => hδB a b w hw) (by omega)
    let R' : V → V → Prop := fun u w => R u w ∧ (u, w) ∉ E1
    have hδ'A : ∀ u ∈ Acl a, δ - r ≤ #((Bcl b).filter (R' u ·)) := by
      intro u hu
      have hs : (Bcl b).filter (R u ·) ⊆ (Bcl b).filter (R' u ·) ∪
          (E1.filter (·.1 = u)).image Prod.snd := by
        intro w hw
        rw [mem_filter] at hw
        by_cases hE : (u, w) ∈ E1
        · exact mem_union_right _ (mem_image.2 ⟨(u, w), mem_filter.2 ⟨hE, rfl⟩, rfl⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨hw.1, hw.2, hE⟩)
      have c1 := card_le_card hs
      have c2 := card_union_le ((Bcl b).filter (R' u ·)) ((E1.filter (·.1 = u)).image Prod.snd)
      have c3 : #((E1.filter (·.1 = u)).image Prod.snd) ≤ r :=
        card_image_le.trans (h1U u hu).le
      have := hδA a b u hu
      omega
    have hδ'B : ∀ w ∈ Bcl b, δ - r ≤ #((Acl a).filter (R' · w)) := by
      intro w hw
      have hs : (Acl a).filter (R · w) ⊆ (Acl a).filter (R' · w) ∪
          (E1.filter (·.2 = w)).image Prod.fst := by
        intro u hu
        rw [mem_filter] at hu
        by_cases hE : (u, w) ∈ E1
        · exact mem_union_right _ (mem_image.2 ⟨(u, w), mem_filter.2 ⟨hE, rfl⟩, rfl⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨hu.1, hu.2, hE⟩)
      have c1 := card_le_card hs
      have c2 := card_union_le ((Acl a).filter (R' · w)) ((E1.filter (·.2 = w)).image Prod.fst)
      have c3 : #((E1.filter (·.2 = w)).image Prod.fst) ≤ r :=
        card_image_le.trans (h1W w hw).le
      have := hδB a b w hw
      omega
    obtain ⟨E2, h2, h2U, h2W⟩ := exists_regular_bipartite_small (r := r) (δ := δ - r) R' (hA a) (hB b)
      (fun u hu => by convert hδ'A u hu) (fun w hw => by convert hδ'B w hw)
      (by omega)
    refine ⟨E1, E2, h1, fun p hp => ⟨(h2 p hp).1, (h2 p hp).2.1, (h2 p hp).2.2.1⟩, h1U, h1W,
      h2U, h2W, disjoint_left.2 fun p hp1 hp2 => (h2 p hp2).2.2.2 hp1⟩
  choose E1 E2 h1 h2 h3 h4 h5 h6 h7 using key
  exact ⟨E1, E2, h1, h2, h3, h4, h5, h6, h7⟩

/-- The (symmetric) reserve relation of a family of sets of pairs. -/
def resRel {K : ℕ} (E : Fin K → Fin K → Finset (V × V)) (u w : V) : Prop :=
  ∃ a b, (u, w) ∈ E a b ∨ (w, u) ∈ E a b

omit [Fintype V] [DecidableEq V] in
theorem resRel.symm {K : ℕ} {E : Fin K → Fin K → Finset (V × V)} {u w : V} (h : resRel E u w) :
    resRel E w u := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, h.symm⟩

section Clusters

variable {K : ℕ} {Acl Bcl : Fin K → Finset V} {E : Fin K → Fin K → Finset (V × V)}

omit [Fintype V] in
theorem resRel_cases (hAA : Pairwise fun i j => Disjoint (Acl i) (Acl j))
    (hBB : Pairwise fun i j => Disjoint (Bcl i) (Bcl j)) (hAB : ∀ i j, Disjoint (Acl i) (Bcl j))
    (hE : ∀ a b, ∀ p ∈ E a b, p.1 ∈ Acl a ∧ p.2 ∈ Bcl b) {a b : Fin K} {u w : V}
    (hu : u ∈ Acl a) (hw : w ∈ Bcl b) : resRel E u w ↔ (u, w) ∈ E a b := by
  constructor
  · rintro ⟨a', b', h | h⟩
    · obtain ⟨h1, h2⟩ := hE a' b' _ h
      have e1 : a' = a := by
        by_contra hne; exact disjoint_left.1 (hAA hne) h1 hu
      have e2 : b' = b := by
        by_contra hne; exact disjoint_left.1 (hBB hne) h2 hw
      subst e1 e2; exact h
    · obtain ⟨h1, -⟩ := hE a' b' _ h
      exact absurd hw (disjoint_left.1 (hAB a' b) h1)
  · intro h; exact ⟨a, b, Or.inl h⟩

omit [Fintype V] in
/-- A vertex of `B_b` has exactly `r` reserve neighbours in `A_a`. -/
theorem card_resRel_B (hAA : Pairwise fun i j => Disjoint (Acl i) (Acl j))
    (hBB : Pairwise fun i j => Disjoint (Bcl i) (Bcl j)) (hAB : ∀ i j, Disjoint (Acl i) (Bcl j))
    (hE : ∀ a b, ∀ p ∈ E a b, p.1 ∈ Acl a ∧ p.2 ∈ Bcl b) {r : ℕ}
    (hW : ∀ a b, ∀ w ∈ Bcl b, #((E a b).filter (·.2 = w)) = r) (a : Fin K) {b : Fin K} {w : V}
    (hw : w ∈ Bcl b) : #((Acl a).filter (resRel E w ·)) = r := by
  rw [← hW a b w hw]
  refine card_bij (fun u _ => (u, w)) (fun u hu => ?_) (fun u _ u' _ h => by simpa using h)
    (fun p hp => ?_)
  · rw [mem_filter] at hu ⊢
    exact ⟨(resRel_cases hAA hBB hAB hE hu.1 hw).1 hu.2.symm, rfl⟩
  · rw [mem_filter] at hp
    refine ⟨p.1, mem_filter.2 ⟨(hE a b p hp.1).1, ?_⟩, Prod.ext rfl hp.2.symm⟩
    exact (resRel_cases hAA hBB hAB hE (hE a b p hp.1).1 hw).2 (by rw [← hp.2]; exact hp.1)
      |>.symm

omit [Fintype V] in
/-- A vertex of `A_a` has exactly `r` reserve neighbours in `B_b`. -/
theorem card_resRel_A (hAA : Pairwise fun i j => Disjoint (Acl i) (Acl j))
    (hBB : Pairwise fun i j => Disjoint (Bcl i) (Bcl j)) (hAB : ∀ i j, Disjoint (Acl i) (Bcl j))
    (hE : ∀ a b, ∀ p ∈ E a b, p.1 ∈ Acl a ∧ p.2 ∈ Bcl b) {r : ℕ}
    (hU : ∀ a b, ∀ u ∈ Acl a, #((E a b).filter (·.1 = u)) = r) {a : Fin K} (b : Fin K) {u : V}
    (hu : u ∈ Acl a) : #((Bcl b).filter (resRel E u ·)) = r := by
  rw [← hU a b u hu]
  refine card_bij (fun w _ => (u, w)) (fun w hw => ?_) (fun w _ w' _ h => by simpa using h)
    (fun p hp => ?_)
  · rw [mem_filter] at hw ⊢
    exact ⟨(resRel_cases hAA hBB hAB hE hu hw.1).1 hw.2, rfl⟩
  · rw [mem_filter] at hp
    refine ⟨p.2, mem_filter.2 ⟨(hE a b p hp.1).2, ?_⟩, Prod.ext hp.2.symm rfl⟩
    exact (resRel_cases hAA hBB hAB hE hu (hE a b p hp.1).2).2 (by rw [← hp.2]; exact hp.1)

end Clusters

end CKLOT
