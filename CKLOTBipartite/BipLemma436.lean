/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipLemma435Full

/-!
# Lemma 4.3.6: decomposing the global graph

`G^A_glob` is the union of the leftovers `G^A_{ij} = H^A_{ij} − F^A_{ij}` of Lemma 4.3.5; since the
localized slices partition `G[A']`, it is `orientPairs G A' \ ⋃_{ij} F^A_{ij}` (`globSet`).

* `glob_side`: `e(G_glob) + K²N = e(X')` and `Δ(G_glob) ≤ K² r`.
* `pathsys_of_edges`: Lemma 4.3.4 for an oriented edge set (any `E ⊆ orientPairs G univ`), with
  exact class sizes `⌊e/k⌋`, `⌊e/k⌋ + 1` (the latter `e mod k` times).
* `lemma_4_3_6`: (i) `e(G^A_glob) − e(G^B_glob) = (a − b)k`, (ii) `Δ ≤ K²r`, (iii)/(iv) the
  decompositions into `k` path systems with interior vertices in `A₀` (resp. `B₀`) of sizes
  `a + q'` / `a + q' + 1` (resp. `b + q'` / `b + q' + 1`), `k* = e(G^A_glob) mod k` large ones on
  both sides. (v) is left to the caller (sizes are `≤ e(X')/k + 1`).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A decomposition of an oriented edge set `E` into `k` path systems `P_s` (edge sets `Q_s`)
with interior vertices in `X₀`, `ts` of size `L + 1` and the others of size `L`. -/
structure IsPSDecomp (R : V → V → Prop) (E : Finset (V × V)) (X₀ : Finset V) (k L ts : ℕ)
    (Q : Fin k → Finset (V × V)) (P : Fin k → Finset (List V)) : Prop where
  part_sub : ∀ s, Q s ⊆ E
  part : ∀ p ∈ E, ∃! s, p ∈ Q s
  size : ∀ s, #(Q s) = L ∨ #(Q s) = L + 1
  size_big : #(univ.filter fun s => #(Q s) = L + 1) = ts
  path : ∀ s, IsPathSys R (P s)
  inner : ∀ s, ∀ p ∈ P s, ∀ v ∈ p.tail.dropLast, v ∈ X₀
  edges : ∀ s u v, psAdj (P s) u v ↔ (u, v) ∈ Q s ∨ (v, u) ∈ Q s

theorem edgeDeg_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Finset (V × V)) (v : V) :
    edgeDeg (s.biUnion f) v ≤ ∑ x ∈ s, edgeDeg (f x) v := by
  classical
  unfold edgeDeg
  rw [filter_biUnion]
  exact card_biUnion_le

/-- The global graph of one side. -/
noncomputable def globSet (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ} (X' : Finset V)
    (F : Fin K → Fin K → Finset (V × V)) : Finset (V × V) :=
  orientPairs G X' \ (univ : Finset (Fin K × Fin K)).biUnion fun ij => F ij.1 ij.2

theorem orientPairs_bipSlice_sub {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ} (X' : Finset V)
    (σ : V → V → Fin K × Fin K) (i j : Fin K) :
    orientPairs (bipSlice G X' σ i j) univ ⊆ orientPairs G X' := by
  intro p hp
  rw [mem_orientPairs] at hp ⊢
  have h := bipSlice_adj.1 hp.1.2.2
  exact ⟨⟨h.2.1, h.2.2.1, h.1⟩, hp.2⟩

/-- **The global graph of one side**: `e(G_glob) + K²N = e(X')` and `Δ(G_glob) ≤ K²r`. -/
theorem glob_side {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ} {X' : Finset V}
    {σ : V → V → Fin K × Fin K}
    (hcover : ∀ u v, G.Adj u v → u ∈ X' → v ∈ X' → ∃ i j, (bipSlice G X' σ i j).Adj u v)
    (huniq : ∀ i j k l u v, (bipSlice G X' σ i j).Adj u v → (bipSlice G X' σ k l).Adj u v →
      i = k ∧ j = l)
    (F : Fin K → Fin K → Finset (V × V))
    (hF : ∀ i j, F i j ⊆ orientPairs (bipSlice G X' σ i j) univ) {N r : ℕ}
    (hN : ∀ i j, #(F i j) = N)
    (hr : ∀ i j v, edgeDeg (orientPairs (bipSlice G X' σ i j) univ \ F i j) v ≤ r) :
    globSet G X' F ⊆ orientPairs G X' ∧ #(globSet G X' F) + K ^ 2 * N = #(orientPairs G X') ∧
      ∀ v, edgeDeg (globSet G X' F) v ≤ K ^ 2 * r := by
  classical
  set U := (univ : Finset (Fin K × Fin K)).biUnion fun ij => F ij.1 ij.2 with hU
  have hUsub : U ⊆ orientPairs G X' := by
    intro p hp
    rw [mem_biUnion] at hp
    obtain ⟨ij, -, hp⟩ := hp
    exact orientPairs_bipSlice_sub X' σ ij.1 ij.2 (hF _ _ hp)
  have hdisj : ((univ : Finset (Fin K × Fin K)) : Set (Fin K × Fin K)).PairwiseDisjoint
      fun ij => F ij.1 ij.2 := by
    intro ij _ kl _ hne
    rw [Function.onFun, disjoint_left]
    intro p hp hp'
    have h1 := (mem_orientPairs.1 (hF _ _ hp)).1.2.2
    have h2 := (mem_orientPairs.1 (hF _ _ hp')).1.2.2
    obtain ⟨e1, e2⟩ := huniq _ _ _ _ _ _ h1 h2
    exact hne (Prod.ext e1 e2)
  have hUc : #U = K ^ 2 * N := by
    rw [hU, card_biUnion hdisj, sum_congr rfl fun ij _ => hN ij.1 ij.2, sum_const, card_univ,
      Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    ring
  refine ⟨sdiff_subset, ?_, fun v => ?_⟩
  · have := card_sdiff_add_card_eq_card hUsub
    rw [← hUc]
    exact this
  · -- `G_glob ⊆ ⋃ (E_ij \ F_ij)`
    have hsub : globSet G X' F ⊆ (univ : Finset (Fin K × Fin K)).biUnion
        fun ij => orientPairs (bipSlice G X' σ ij.1 ij.2) univ \ F ij.1 ij.2 := by
      intro p hp
      rw [globSet, mem_sdiff] at hp
      obtain ⟨hp1, hp2⟩ := hp
      have h := mem_orientPairs.1 hp1
      obtain ⟨i, j, hij⟩ := hcover _ _ h.1.2.2 h.1.1 h.1.2.1
      rw [mem_biUnion]
      refine ⟨(i, j), mem_univ _, mem_sdiff.2 ⟨mem_orientPairs.2 ⟨⟨mem_univ _, mem_univ _, hij⟩,
        h.2⟩, fun hF' => hp2 (mem_biUnion.2 ⟨(i, j), mem_univ _, hF'⟩)⟩⟩
    calc edgeDeg (globSet G X' F) v ≤ edgeDeg ((univ : Finset (Fin K × Fin K)).biUnion
          fun ij => orientPairs (bipSlice G X' σ ij.1 ij.2) univ \ F ij.1 ij.2) v :=
          edgeDeg_mono hsub v
      _ ≤ ∑ ij : Fin K × Fin K, edgeDeg (orientPairs (bipSlice G X' σ ij.1 ij.2) univ \
          F ij.1 ij.2) v := edgeDeg_biUnion_le _ _ v
      _ ≤ ∑ _ij : Fin K × Fin K, r := sum_le_sum fun ij _ => hr ij.1 ij.2 v
      _ = K ^ 2 * r := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]; ring

/-- **Lemma 4.3.4 for an oriented edge set**, with exact class sizes. -/
theorem pathsys_of_edges (G : SimpleGraph V) [DecidableRel G.Adj] {E : Finset (V × V)}
    (hE : E ⊆ orientPairs G univ) (X₀ : Finset V) {k : ℕ} (hk : 0 < k)
    (hΔ : ∀ v, edgeDeg E v ≤ 2 * k - 2) (hA : ∀ v, v ∉ X₀ → edgeDeg E v ≤ k - 1)
    (hA₀ : #X₀ ≤ k - 1) :
    ∃ Q P, IsPSDecomp G.Adj E X₀ k (#E / k) (#E % k) Q P := by
  classical
  let H' : SimpleGraph V := SimpleGraph.fromRel fun u v => (u, v) ∈ E
  have hH'adj : ∀ u v, H'.Adj u v ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
    intro u v
    simp only [H', SimpleGraph.fromRel_adj]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨fun huv => ?_, h⟩
      subst huv
      rcases h with h | h <;> exact orientPairs_ne (hE h) rfl
  have hH'le : H' ≤ G := fun u v h => by
    rcases (hH'adj u v).1 h with h | h
    · exact (mem_orientPairs.1 (hE h)).1.2.2
    · exact (mem_orientPairs.1 (hE h)).1.2.2.symm
  have hOF : orientPairs H' univ = E := by
    ext p
    rw [mem_orientPairs]
    constructor
    · rintro ⟨⟨-, -, h⟩, hord⟩
      rcases (hH'adj _ _).1 h with h | h
      · exact h
      · have := (mem_orientPairs.1 (hE h)).2
        simp only at this
        omega
    · intro hp
      exact ⟨⟨mem_univ _, mem_univ _, (hH'adj _ _).2 (Or.inl hp)⟩, (mem_orientPairs.1 (hE hp)).2⟩
  have hdeg : ∀ v, H'.degree v ≤ edgeDeg E v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    unfold edgeDeg
    refine card_le_card_of_injOn (fun w => if (v, w) ∈ E then (v, w) else (w, v)) ?_ ?_
    · intro w hw
      have hw' := (SimpleGraph.mem_neighborFinset _ _ _).1 (mem_coe.1 hw)
      refine mem_coe.2 (mem_filter.2 ?_)
      rcases (hH'adj v w).1 hw' with h | h
      · simp only [h, ↓reduceIte, true_or, and_self]
      · by_cases h' : (v, w) ∈ E
        · simp only [h', ↓reduceIte, true_or, and_self]
        · simp only [h', ↓reduceIte, or_true, and_true]; exact h
    · intro w hw w' hw' h
      have h1 := (SimpleGraph.mem_neighborFinset _ _ _).1 (mem_coe.1 hw)
      have h2 := (SimpleGraph.mem_neighborFinset _ _ _).1 (mem_coe.1 hw')
      have n1 := H'.ne_of_adj h1
      have n2 := H'.ne_of_adj h2
      simp only at h
      split_ifs at h with c1 c2 c2 <;> simp only [Prod.mk.injEq] at h
      · exact h.2
      · exact absurd h.2.symm n1
      · exact absurd h.1 n1.symm
      · exact h.1
  have hnb : ∀ v, neighboursIn H' X₀ v ≤ #X₀ := fun v => by
    unfold neighboursIn
    exact card_le_card fun w hw => (mem_filter.1 hw).2
  obtain ⟨Q, P, hQ1, hQ2, hQ3, hP1, hP2, hP3⟩ := lemma_4_3_4 H' X₀ hk
    (fun v => (hdeg v).trans (hΔ v)) (fun v hv => (hdeg v).trans (hA v hv))
    (fun v _ => (hnb v).trans hA₀)
  rw [hOF] at hQ1 hQ2
  have hts : #E % k < k := Nat.mod_lt _ hk
  obtain ⟨hsz, hszb⟩ := equitable_exact (fun s => #(Q s)) (fun a b => hQ3 a b)
    (by rw [sum_card_parts hQ1 hQ2]; exact (Nat.div_add_mod' #E k).symm) hts
  exact ⟨Q, P, hQ1, hQ2, hsz, hszb, fun s => (hP1 s).mono fun u v h => hH'le h, hP2, hP3⟩

/-- **Lemma 4.3.6.** -/
theorem lemma_4_3_6 {G : SimpleGraph V} [DecidableRel G.Adj] {ε ε' ε₁ ε₂ : ℝ}
    {K D t k LA LB ts r : ℕ} {A A₀ B B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    {σA σB : V → V → Fin K × Fin K}
    (hB : IsBiFramework G ε ε' K D A A₀ B B₀)
    (hSA : IsLocSlices G K ε₁ ε₂ A₀ Acl σA) (hSB : IsLocSlices G K ε₁ ε₂ B₀ Bcl σB)
    (hAcl : clusterUnion Acl = A) (hBcl : clusterUnion Bcl = B)
    (FA FB : Fin K → Fin K → Finset (V × V))
    (hFA : ∀ i j, FA i j ⊆ orientPairs (bipSlice G (A₀ ∪ clusterUnion Acl) σA i j) univ)
    (hFB : ∀ i j, FB i j ⊆ orientPairs (bipSlice G (B₀ ∪ clusterUnion Bcl) σB i j) univ)
    (hNA : ∀ i j, #(FA i j) = LA * t + ts) (hNB : ∀ i j, #(FB i j) = LB * t + ts)
    (hrA : ∀ i j v,
      edgeDeg (orientPairs (bipSlice G (A₀ ∪ clusterUnion Acl) σA i j) univ \ FA i j) v ≤ r)
    (hrB : ∀ i j v,
      edgeDeg (orientPairs (bipSlice G (B₀ ∪ clusterUnion Bcl) σB i j) univ \ FB i j) v ≤ r)
    (hLab : LA + #B₀ = LB + #A₀) (hDk : 2 * (K ^ 2 * t + k) = D) (hk : 0 < k)
    (hrk : K ^ 2 * r + 2 ≤ 2 * k)
    (hintk : ε' * (Fintype.card V : ℝ) + 1 ≤ k)
    (hA₀k : #A₀ + 1 ≤ k) (hB₀k : #B₀ + 1 ≤ k) :
    #(globSet G (A₀ ∪ clusterUnion Acl) FA) + #B₀ * k =
        #(globSet G (B₀ ∪ clusterUnion Bcl) FB) + #A₀ * k ∧
      (∀ v, edgeDeg (globSet G (A₀ ∪ clusterUnion Acl) FA) v ≤ K ^ 2 * r) ∧
      (∀ v, edgeDeg (globSet G (B₀ ∪ clusterUnion Bcl) FB) v ≤ K ^ 2 * r) ∧
      #(globSet G (A₀ ∪ clusterUnion Acl) FA) % k = #(globSet G (B₀ ∪ clusterUnion Bcl) FB) % k ∧
      #(globSet G (A₀ ∪ clusterUnion Acl) FA) / k + #B₀ =
        #(globSet G (B₀ ∪ clusterUnion Bcl) FB) / k + #A₀ ∧
      (∃ Q P, IsPSDecomp G.Adj (globSet G (A₀ ∪ clusterUnion Acl) FA) A₀ k
        (#(globSet G (A₀ ∪ clusterUnion Acl) FA) / k)
        (#(globSet G (A₀ ∪ clusterUnion Acl) FA) % k) Q P) ∧
      (∃ Q P, IsPSDecomp G.Adj (globSet G (B₀ ∪ clusterUnion Bcl) FB) B₀ k
        (#(globSet G (B₀ ∪ clusterUnion Bcl) FB) / k)
        (#(globSet G (B₀ ∪ clusterUnion Bcl) FB) % k) Q P) := by
  classical
  obtain ⟨gA1, gA2, gA3⟩ := glob_side hSA.cover hSA.unique FA hFA hNA hrA
  obtain ⟨gB1, gB2, gB3⟩ := glob_side hSB.cover hSB.unique FB hFB hNB hrB
  set GA := globSet G (A₀ ∪ clusterUnion Acl) FA with hGA
  set GB := globSet G (B₀ ∪ clusterUnion Bcl) FB with hGB
  set a := #A₀
  set b := #B₀
  -- (i)
  have hPA : #(pairs G (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)) =
      2 * #(orientPairs G (A₀ ∪ clusterUnion Acl)) := card_pairs_eq_two_mul _
  have hPB : #(pairs G (B₀ ∪ clusterUnion Bcl) (B₀ ∪ clusterUnion Bcl)) =
      2 * #(orientPairs G (B₀ ∪ clusterUnion Bcl)) := card_pairs_eq_two_mul _
  have hab : b ≤ a := hB.b_le_a
  have hbal : #(pairs G (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)) =
      #(pairs G (B₀ ∪ clusterUnion Bcl) (B₀ ∪ clusterUnion Bcl)) + (a - b) * D := by
    have h := hB.bal.b1
    rw [card_union_of_disjoint hB.part.1, card_union_of_disjoint hB.part.2.1, hB.card_eq] at h
    rw [hAcl, hBcl, union_comm A₀, union_comm B₀]
    have : ((#(pairs G (A ∪ A₀) (A ∪ A₀)) : ℕ) : ℤ) =
        #(pairs G (B ∪ B₀) (B ∪ B₀)) + ((a - b : ℕ) : ℤ) * D := by
      rw [Nat.cast_sub hab]; push_cast at h ⊢; linarith
    exact_mod_cast this
  have hi : #GA + b * k = #GB + a * k := by
    -- `e_A = e(A') − K²(LA t + ts)`, `e_B = e(B') − K²(LB t + ts)`,
    -- `e(A') − e(B') = (a − b)D/2`, `LA − LB = a − b`, `D/2 = K²t + k`
    have e1 : #(orientPairs G (A₀ ∪ clusterUnion Acl)) =
        #(orientPairs G (B₀ ∪ clusterUnion Bcl)) + (a - b) * (K ^ 2 * t + k) := by
      have : 2 * #(orientPairs G (A₀ ∪ clusterUnion Acl)) =
          2 * (#(orientPairs G (B₀ ∪ clusterUnion Bcl)) + (a - b) * (K ^ 2 * t + k)) := by
        rw [← hPA, hbal, hPB, ← hDk]; ring
      omega
    have e2 : LA = LB + (a - b) := by omega
    rw [e2] at gA2
    have e3 : K ^ 2 * ((LB + (a - b)) * t + ts) = K ^ 2 * (LB * t + ts) + (a - b) * (K ^ 2 * t) :=
      by ring
    rw [e3, e1] at gA2
    have e4 : (a - b) * (K ^ 2 * t + k) = (a - b) * (K ^ 2 * t) + (a - b) * k := by ring
    rw [e4] at gA2
    have e5 : (a - b) * k + b * k = a * k := by rw [← add_mul, Nat.sub_add_cancel hab]
    omega
  have hmod : #GA % k = #GB % k := by
    have : #GA = #GB + (a - b) * k := by
      have e5 : (a - b) * k + b * k = a * k := by rw [← add_mul, Nat.sub_add_cancel hab]
      omega
    rw [this, Nat.add_mul_mod_self_right]
  have hdiv : #GA / k + b = #GB / k + a := by
    have : #GA = #GB + (a - b) * k := by
      have e5 : (a - b) * k + b * k = a * k := by rw [← add_mul, Nat.sub_add_cancel hab]
      omega
    rw [this, Nat.add_mul_div_right _ _ hk]
    omega
  -- (iii), (iv)
  have hsubA : GA ⊆ orientPairs G univ := fun p hp => by
    have := mem_orientPairs.1 (gA1 hp)
    exact mem_orientPairs.2 ⟨⟨mem_univ _, mem_univ _, this.1.2.2⟩, this.2⟩
  have hsubB : GB ⊆ orientPairs G univ := fun p hp => by
    have := mem_orientPairs.1 (gB1 hp)
    exact mem_orientPairs.2 ⟨⟨mem_univ _, mem_univ _, this.1.2.2⟩, this.2⟩
  have hΔA : ∀ v, edgeDeg GA v ≤ 2 * k - 2 := fun v => by have := gA3 v; omega
  have hΔB : ∀ v, edgeDeg GB v ≤ 2 * k - 2 := fun v => by have := gB3 v; omega
  have hintNat : ∀ {X X₀ : Finset V} {GX : Finset (V × V)}, GX ⊆ orientPairs G (X₀ ∪ X) →
      (∀ v ∈ X, (neighboursIn G (X ∪ X₀) v : ℝ) ≤ ε' * Fintype.card V) →
      ∀ v, v ∉ X₀ → edgeDeg GX v ≤ k - 1 := by
    intro X X₀ GX hGX hint v hv
    by_cases hvX : v ∈ X
    · have h1 := (edgeDeg_mono hGX v).trans (edgeDeg_orientPairs_le _ v)
      have h2 := hint v hvX
      have h3 : (neighboursIn G (X₀ ∪ X) v : ℝ) + 1 ≤ k := by
        rw [union_comm]; linarith [hintk]
      have h4 : neighboursIn G (X₀ ∪ X) v + 1 ≤ k := by exact_mod_cast h3
      omega
    · have : edgeDeg GX v = 0 := by
        have := edgeDeg_mono hGX v
        rw [edgeDeg_orientPairs_of_not_mem (fun h => by
          rcases mem_union.1 h with h | h
          · exact hv h
          · exact hvX h)] at this
        omega
      omega
  have hAA : ∀ v, v ∉ A₀ → edgeDeg GA v ≤ k - 1 :=
    hintNat (X := clusterUnion Acl) gA1 (by rw [hAcl]; exact hB.intA)
  have hBB : ∀ v, v ∉ B₀ → edgeDeg GB v ≤ k - 1 :=
    hintNat (X := clusterUnion Bcl) gB1 (by rw [hBcl]; exact hB.intB)
  exact ⟨hi, gA3, gB3, hmod, hdiv,
    pathsys_of_edges G hsubA A₀ hk hΔA hAA (by omega),
    pathsys_of_edges G hsubB B₀ hk hΔB hBB (by omega)⟩

end CKLOT
