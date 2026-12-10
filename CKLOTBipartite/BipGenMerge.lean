/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.EllMergeStep

/-!
# Merging through an arbitrary set of a cluster (for Lemma 5.4.1 with general path sequences)

P4a merges the cycles of a 1-factor through a whole cluster `V_{i+2}`, which every orbit meets
because the path sequences there are home-local. For the general balanced extensions of the
bipartite case the merging set is `S = V_c ∖ Tails` (a cluster minus the tails of the path
sequence), and not every orbit needs to meet it. This file provides:

* `sub_D_conds`: the hypotheses of the sparse-pair merging lemmas for the digraph
  `a → b ⟺ H'' a (σ b)` on `S`, from hypotheses phrased in `X` (with `m/2 ≤ |S| ≤ m`).
* `exists_partial_merge`: the arcs of `σ` leaving `S` are replaced by arcs of `H''` into `σ(S)`;
  orbits of `σ` stay inside orbits of the result (coarsening) and all of `S` lies in one orbit
  (PALOMAR-2026-11-22-000032's `exists_cut_merge_of_sparse_superregular_pair`, which does not need
  every orbit to meet `S`).
* `exists_ordered_sub_merge`: if `σ` is a single cycle, the arcs leaving `S` are replaced so that the
  result is a single cycle visiting a prescribed list `L ⊆ S` in order (Lemma 5.4.5).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

universe u

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- The hypotheses of the sparse-pair merging lemmas on `S`, read through `σ`. -/
theorem sub_D_conds {σ : Equiv.Perm X} {S : Finset X} {H'' : X → X → Prop} {m : ℕ} {p ε : ℝ}
    (hp : 0 ≤ p) (hSm : (m : ℝ) ≤ 2 * #S) (hSm' : (#S : ℝ) ≤ m)
    (hout : ∀ a ∈ S, 1 / 4 * p * m ≤ (#((S.image σ).filter (H'' a ·)) : ℝ))
    (hin : ∀ b ∈ S, 1 / 4 * p * m ≤ (#(S.filter (H'' · (σ b))) : ℝ))
    (hcod1 : ∀ b ∈ S, ∀ b' ∈ S, b ≠ b' →
      (#(S.filter fun a => H'' a (σ b) ∧ H'' a (σ b')) : ℝ) ≤ 2 * p ^ 2 * m)
    (hcod2 : ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' →
      (#((S.image σ).filter fun y => H'' a y ∧ H'' a' y) : ℝ) ≤ 2 * p ^ 2 * m)
    (hdens : ∀ A ⊆ S, ∀ B ⊆ S, ε * #S ≤ (#A : ℝ) → ε * #S ≤ (#B : ℝ) →
      (1 - ε) * p * #A * #B ≤ ((∑ b ∈ B, #(A.filter (H'' · (σ b))) : ℕ) : ℝ)) :
    (∀ v : S, 1 / 4 * p * (#S : ℝ) ≤
        (inDegree (⟨fun a b => H'' a (σ b)⟩ : Digraph S) v : ℝ)) ∧
      (∀ v : S, 1 / 4 * p * (#S : ℝ) ≤
        (outDegree (⟨fun a b => H'' a (σ b)⟩ : Digraph S) v : ℝ)) ∧
      (∀ x y : S, x ≠ y → (commonInNeighbours (⟨fun a b => H'' a (σ b)⟩ : Digraph S) x y : ℝ) ≤
        (p / (1 / 2)) ^ 2 * #S) ∧
      (∀ x y : S, x ≠ y → (commonInNeighbours (reverseArcs
        (⟨fun a b => H'' a (σ b)⟩ : Digraph S)) x y : ℝ) ≤ (p / (1 / 2)) ^ 2 * #S) ∧
      (∀ A B : Finset S, ε * (#S : ℝ) ≤ (#A : ℝ) → ε * (#S : ℝ) ≤ (#B : ℝ) →
        (1 - ε) * p * (#A : ℝ) * (#B : ℝ) ≤
          (incidences (⟨fun a b => H'' a (σ b)⟩ : Digraph S) A B : ℝ)) := by
  set T := S.image σ with hT
  have hσST : ∀ b ∈ S, σ b ∈ T := fun b hb => mem_image_of_mem σ hb
  have hinj : Set.InjOn σ ↑S := fun a _ b _ h => σ.injective h
  have hST : #S = #T := (card_image_of_injective S σ.injective).symm
  let D : Digraph S := ⟨fun a b => H'' a (σ b)⟩
  have hpm : 1 / 4 * p * (#S : ℝ) ≤ 1 / 4 * p * m := by
    have := mul_le_mul_of_nonneg_left hSm' (by positivity : (0 : ℝ) ≤ 1 / 4 * p)
    linarith
  have hcm : 2 * p ^ 2 * (m : ℝ) ≤ (p / (1 / 2)) ^ 2 * #S := by
    have : (p / (1 / 2)) ^ 2 * (#S : ℝ) = 2 * p ^ 2 * (2 * #S) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hSm (by positivity)
  refine ⟨fun v => ?_, fun v => ?_, fun x y hxy => ?_, fun x y hxy => ?_, fun A B hA hB => ?_⟩
  · have e : inDegree D v = #(S.filter (H'' · (σ v))) := by
      unfold inDegree inNeighbours
      convert card_filter_subtype (S := S) (fun a => H'' a (σ v)) using 2
    show _ ≤ (inDegree D v : ℝ)
    rw [e]
    exact hpm.trans (hin v v.2)
  · have e : outDegree D v = #(T.filter (H'' v ·)) := by
      unfold outDegree
      convert card_filter_subtype_map σ hσST hinj hST (H'' v) using 2
    show _ ≤ (outDegree D v : ℝ)
    rw [e]
    exact hpm.trans (hout v v.2)
  · have e : commonInNeighbours D x y = #(S.filter fun a => H'' a (σ x) ∧ H'' a (σ y)) := by
      unfold commonInNeighbours
      convert card_filter_subtype (S := S) (fun a => H'' a (σ x) ∧ H'' a (σ y)) using 2 <;>
        (ext; simp [D])
    show (commonInNeighbours D x y : ℝ) ≤ _
    rw [e]
    exact (hcod1 x x.2 y y.2 (fun h => hxy (Subtype.ext h))).trans hcm
  · have e : commonInNeighbours (reverseArcs D) x y =
        #(T.filter fun z => H'' x z ∧ H'' y z) := by
      unfold commonInNeighbours reverseArcs
      convert card_filter_subtype_map σ hσST hinj hST
        (fun z => H'' x z ∧ H'' y z) using 2 <;> (ext; simp [D])
    show (commonInNeighbours (reverseArcs D) x y : ℝ) ≤ _
    rw [e]
    exact (hcod2 x x.2 y y.2 (fun h => hxy (Subtype.ext h))).trans hcm
  · let A' : Finset X := A.map (Function.Embedding.subtype _)
    let B' : Finset X := B.map (Function.Embedding.subtype _)
    have hA' : A' ⊆ S := fun x hx => by
      obtain ⟨a, -, rfl⟩ := mem_map.mp hx; exact a.2
    have hB' : B' ⊆ S := fun x hx => by
      obtain ⟨b, -, rfl⟩ := mem_map.mp hx; exact b.2
    have hcA : #A' = #A := card_map _
    have hcB : #B' = #B := card_map _
    have h := hdens A' hA' B' hB' (by rw [hcA]; exact hA) (by rw [hcB]; exact hB)
    rw [hcA, hcB] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    unfold incidences inNeighbours
    rw [sum_map]
    refine sum_congr rfl fun v _ => ?_
    rw [filter_map, card_map]
    congr 1

/-- **Partial merging through a set** `S`: the arcs of `σ` leaving `S` are replaced by arcs of `H''`
into `σ(S)`; the orbits of `σ` are coarsened and `S` lies in a single orbit. -/
theorem exists_partial_merge (p ε : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 10240) :
    ∃ N : ℕ, ∀ {X : Type u} [Fintype X] [DecidableEq X] (m : ℕ) (σ : Equiv.Perm X)
      (S : Finset X) (H'' : X → X → Prop),
      N ≤ m → (16 : ℝ) * m ≤ (1 / 8 * p * m) ^ 2 → (m : ℝ) ≤ 2 * #S → (#S : ℝ) ≤ m →
      (∀ a ∈ S, 1 / 4 * p * m ≤ (#((S.image σ).filter (H'' a ·)) : ℝ)) →
      (∀ b ∈ S, 1 / 4 * p * m ≤ (#(S.filter (H'' · (σ b))) : ℝ)) →
      (∀ b ∈ S, ∀ b' ∈ S, b ≠ b' →
        (#(S.filter fun a => H'' a (σ b) ∧ H'' a (σ b')) : ℝ) ≤ 2 * p ^ 2 * m) →
      (∀ a ∈ S, ∀ a' ∈ S, a ≠ a' →
        (#((S.image σ).filter fun y => H'' a y ∧ H'' a' y) : ℝ) ≤ 2 * p ^ 2 * m) →
      (∀ A ⊆ S, ∀ B ⊆ S, ε * #S ≤ (#A : ℝ) → ε * #S ≤ (#B : ℝ) →
        (1 - ε) * p * #A * #B ≤ ((∑ b ∈ B, #(A.filter (H'' · (σ b))) : ℕ) : ℝ)) →
      ∃ τ' : Equiv.Perm X, (∀ x y, σ.SameCycle x y → τ'.SameCycle x y) ∧
        (∀ x ∈ S, ∀ y ∈ S, τ'.SameCycle x y) ∧ (∀ x ∉ S, τ' x = σ x) ∧
        (∀ x ∈ S, H'' x (τ' x) ∧ ∃ b ∈ S, τ' x = σ b) := by
  have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp.le hp1
  have hp3 : p ^ 3 ≤ p := by
    have : p ^ 3 = p * p ^ 2 := by ring
    rw [this]; exact mul_le_of_le_one_right hp.le hp2
  have hε1 : ε ≤ 1 := by linarith
  have hpε : p ^ 3 * ε ≤ p * ε := mul_le_mul_of_nonneg_right hp3 hε.le
  have hpε' : p * ε ≤ p := mul_le_of_le_one_right hp.le hε1
  have hpe0 : 0 < p * ε := mul_pos hp hε
  obtain ⟨N, hN⟩ := exists_cut_merge_of_sparse_superregular_pair.{u} p ε (1 / 2) (1 / 4)
    (p ^ 3 * ε / 8192) (p / 64) (p / 4) hp hε (by linarith) (by norm_num) (by norm_num)
    (by positivity) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num; linarith)
    (by
      have : (p / 64) * (1 / 4 * p) ^ 2 = p ^ 3 / 1024 := by ring
      rw [this]
      have : p ^ 3 * ε ≤ p ^ 3 := mul_le_of_le_one_right (by positivity) hε1
      linarith)
    (by
      have : (1 - ε) * p * ε = (1 - ε) * (p * ε) := by ring
      rw [this]
      have h1 : (1 / 2) * (p * ε) ≤ (1 - ε) * (p * ε) :=
        mul_le_mul_of_nonneg_right (by linarith) hpe0.le
      linarith)
  refine ⟨2 * N, ?_⟩
  intro X _ _ m σ S H'' hNm hdiag hSm hSm' hout hin hcod1 hcod2 hdens
  obtain ⟨hin', hout', hcI, hcO, hreg⟩ :=
    sub_D_conds (ε := ε) hp.le hSm hSm' hout hin hcod1 hcod2 hdens
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hNS : N ≤ #S := by
    have h1 : ((2 * N : ℕ) : ℝ) ≤ m := by exact_mod_cast hNm
    have h2 : (N : ℝ) ≤ #S := by push_cast at h1; linarith
    exact_mod_cast h2
  have hdiag' : (16 : ℝ) * #S ≤ (1 / 4 * p * #S) ^ 2 := by
    have h1 : 1 / 8 * p * (m : ℝ) ≤ 1 / 4 * p * #S := by
      have := mul_le_mul_of_nonneg_left hSm (by positivity : (0 : ℝ) ≤ 1 / 8 * p)
      linarith
    have h2 : (1 / 8 * p * (m : ℝ)) ^ 2 ≤ (1 / 4 * p * #S) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    linarith
  obtain ⟨M, hM, hcoarse, htouch⟩ := hN σ S ⟨fun a b => H'' a (σ b)⟩ hNS
    (by simpa using hdiag') (by simpa using hin') (by simpa using hout')
    (by simpa using hcI) (by simpa using hcO) (by simpa using hreg)
  refine ⟨replacedSuccessor σ S M, hcoarse, fun x hx y hy =>
    htouch x y (touchesCut_of_mem σ hx) (touchesCut_of_mem σ hy), fun x hx => ?_,
    fun x hx => ⟨?_, (M ⟨x, hx⟩ : X), (M ⟨x, hx⟩).2, ?_⟩⟩
  · rw [replacedSuccessor, Equiv.trans_apply]
    congr 1
    convert Equiv.Perm.ofSubtype_apply_of_not_mem M hx
  · rw [replacedSuccessor, Equiv.trans_apply]
    convert hM ⟨x, hx⟩ using 2
    convert Equiv.Perm.ofSubtype_apply_of_mem M hx
  · rw [replacedSuccessor, Equiv.trans_apply]
    congr 1
    convert Equiv.Perm.ofSubtype_apply_of_mem M hx

/-- **Ordered merging through a set** `S` of a single cycle `σ`: the arcs leaving `S` are replaced
by arcs of `H''` so that the result is a single cycle visiting the prescribed vertices `L ⊆ S` in
the order of `L`. -/
theorem exists_ordered_sub_merge (p ε : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 10240) :
    ∃ N : ℕ, ∀ {X : Type u} [Fintype X] [DecidableEq X] (m : ℕ) (σ : Equiv.Perm X)
      (S : Finset X) (H'' : X → X → Prop),
      N ≤ m → (16 : ℝ) * m ≤ (1 / 8 * p * m) ^ 2 → (m : ℝ) ≤ 2 * #S → (#S : ℝ) ≤ m →
      (∀ x y, σ.SameCycle x y) →
      (∀ a ∈ S, 1 / 4 * p * m ≤ (#((S.image σ).filter (H'' a ·)) : ℝ)) →
      (∀ b ∈ S, 1 / 4 * p * m ≤ (#(S.filter (H'' · (σ b))) : ℝ)) →
      (∀ b ∈ S, ∀ b' ∈ S, b ≠ b' →
        (#(S.filter fun a => H'' a (σ b) ∧ H'' a (σ b')) : ℝ) ≤ 2 * p ^ 2 * m) →
      (∀ a ∈ S, ∀ a' ∈ S, a ≠ a' →
        (#((S.image σ).filter fun y => H'' a y ∧ H'' a' y) : ℝ) ≤ 2 * p ^ 2 * m) →
      (∀ A ⊆ S, ∀ B ⊆ S, ε * #S ≤ (#A : ℝ) → ε * #S ≤ (#B : ℝ) →
        (1 - ε) * p * #A * #B ≤ ((∑ b ∈ B, #(A.filter (H'' · (σ b))) : ℕ) : ℝ)) →
      ∀ L : List X, L.Nodup → (∀ x ∈ L, x ∈ S) →
        (L.length : ℝ) ≤ (p ^ 3 * ε / 32768) ^ 3 * (m / 2) →
      ∃ τ' : Equiv.Perm X, (∀ x y, τ'.SameCycle x y) ∧ (∀ x ∉ S, τ' x = σ x) ∧
        (∀ x ∈ S, H'' x (τ' x) ∧ ∃ b ∈ S, τ' x = σ b) ∧
        ∃ T' : List X, T'.Nodup ∧ (∀ v, v ∈ T') ∧ CycChain (fun u w => τ' u = w) T' ∧
          L.Sublist T' := by
  have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp.le hp1
  have hp3 : p ^ 3 ≤ p := by
    have : p ^ 3 = p * p ^ 2 := by ring
    rw [this]; exact mul_le_of_le_one_right hp.le hp2
  have hε1 : ε ≤ 1 := by linarith
  have hpε : p ^ 3 * ε ≤ p * ε := mul_le_mul_of_nonneg_right hp3 hε.le
  have hpε' : p * ε ≤ p := mul_le_of_le_one_right hp.le hε1
  have hpe0 : 0 < p * ε := mul_pos hp hε
  obtain ⟨N, hN⟩ := exists_ordered_merge_through_pair.{u} p ε (1 / 2) (1 / 4)
    (p ^ 3 * ε / 32768) (p / 256) (p / 4) hp hε (by linarith) (by norm_num) (by norm_num)
    (by positivity)
    (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num; linarith)
    (by
      have : (p / 256) * (1 / 4 * p) ^ 2 = p ^ 3 / 4096 := by ring
      rw [this]
      have : p ^ 3 * ε ≤ p ^ 3 := mul_le_of_le_one_right (by positivity) hε1
      linarith)
    (by
      have : (1 - ε) * p * ε = (1 - ε) * (p * ε) := by ring
      rw [this]
      have h1 : (1 / 2) * (p * ε) ≤ (1 - ε) * (p * ε) :=
        mul_le_mul_of_nonneg_right (by linarith) hpe0.le
      linarith)
  refine ⟨2 * N + 2, ?_⟩
  intro X _ _ m σ S H'' hNm hdiag hSm hSm' hall hout hin hcod1 hcod2 hdens L hLnd hLS hLlen
  obtain ⟨hin', hout', hcI, hcO, hreg⟩ :=
    sub_D_conds (ε := ε) hp.le hSm hSm' hout hin hcod1 hcod2 hdens
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hNS : N ≤ #S := by
    have h1 : ((2 * N + 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast hNm
    have h2 : (N : ℝ) ≤ #S := by push_cast at h1; linarith
    exact_mod_cast h2
  have hS0 : 0 < #S := by
    have h1 : ((2 * N + 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast hNm
    have h2 : (0 : ℝ) < #S := by push_cast at h1; linarith
    exact_mod_cast h2
  have hdiag' : (16 : ℝ) * #S ≤ (1 / 4 * p * #S) ^ 2 := by
    have h1 : 1 / 8 * p * (m : ℝ) ≤ 1 / 4 * p * #S := by
      have := mul_le_mul_of_nonneg_left hSm (by positivity : (0 : ℝ) ≤ 1 / 8 * p)
      linarith
    have h2 : (1 / 8 * p * (m : ℝ)) ^ 2 ≤ (1 / 4 * p * #S) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    linarith
  obtain ⟨w, hw⟩ := card_pos.mp hS0
  let ps : List (X × S) := L.pmap (fun x hx => (x, ⟨x, hx⟩)) hLS
  have hps1 : ps.map Prod.fst = L := by
    simp only [ps, List.map_pmap]
    exact List.pmap_eq_self.mpr (fun _ _ => rfl)
  have hps2 : ps.map Prod.snd = L.pmap (fun x hx => (⟨x, hx⟩ : S)) hLS := by
    simp only [ps, List.map_pmap]
  have hpsnd : (ps.map Prod.snd).Nodup := by
    rw [hps2]
    exact List.Nodup.pmap (fun a _ b _ h => congrArg Subtype.val h) hLnd
  have hpslen : (ps.length : ℝ) ≤ (p ^ 3 * ε / 32768) ^ 3 * (#S : ℝ) := by
    have e : ps.length = L.length := List.length_pmap
    rw [e]
    refine hLlen.trans ?_
    have : (m : ℝ) / 2 ≤ #S := by linarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hfirst : ∀ q ∈ ps, ∃ n, (σ^[n] q.1) = q.2 ∧ ∀ i < n, (σ^[i] q.1) ∉ S := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hq
    exact ⟨0, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  obtain ⟨τ', h1, h2, h3, T', hT1, hT2, hT3, hT4⟩ := hN σ S H''
    (fun x => ⟨w, hw, hall x w⟩) hNS (by simpa using hdiag') hin' hout' hcI hcO hreg ps hpsnd
    hpslen hfirst
  refine ⟨τ', h1, h2, fun x hx => ⟨h3 x hx, ?_⟩, T', hT1, hT2, hT3, by rwa [hps1] at hT4⟩
  -- the new successor of `x ∈ S` is `σ b` for some `b ∈ S`
  have hsurj : ∀ x ∈ S, ∃ b ∈ S, τ' x = σ b := by
    by_contra hc
    push Not at hc
    obtain ⟨x₀, hx₀, hne⟩ := hc
    -- `τ'` and `σ` agree off `S`, so `τ'(S) = σ(S)`
    have himg : S.image τ' = S.image σ := by
      have hsub : (Sᶜ).image τ' = (Sᶜ).image σ := by
        ext y; simp only [mem_image, mem_compl]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (h2 x hx).symm⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, h2 x hx⟩
      have e1 : S.image τ' = ((Sᶜ).image τ')ᶜ := by
        ext y; simp only [mem_image, mem_compl, not_exists, not_and]
        constructor
        · rintro ⟨x, hx, rfl⟩ z hz he
          exact hz (τ'.injective he ▸ hx)
        · intro h
          refine ⟨τ'.symm y, ?_, by simp⟩
          by_contra hn
          exact h _ hn (by simp)
      have e2 : S.image σ = ((Sᶜ).image σ)ᶜ := by
        ext y; simp only [mem_image, mem_compl, not_exists, not_and]
        constructor
        · rintro ⟨x, hx, rfl⟩ z hz he
          exact hz (σ.injective he ▸ hx)
        · intro h
          refine ⟨σ.symm y, ?_, by simp⟩
          by_contra hn
          exact h _ hn (by simp)
      rw [e1, e2, hsub]
    have : τ' x₀ ∈ S.image σ := himg ▸ mem_image_of_mem τ' hx₀
    obtain ⟨b, hb, he⟩ := mem_image.mp this
    exact hne b hb he.symm
  exact hsurj x hx

end CKLOT
