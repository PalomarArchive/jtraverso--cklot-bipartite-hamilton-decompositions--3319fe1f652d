/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipCover439

/-!
# Lemma 4.3.9 (a)

`unionPS J` is the graph `G(J)` of a family of path systems; `G* = G \ unionPS J`.
`lemma_4_3_9a` takes the conclusions of Corollary 4.3.7 (the global systems `Q_{i,A}`, `Q_{i,B}`
paired by `e`) and of Lemma 4.3.8 (the balanced exceptional systems `J τ z`), and returns the `k`
`2`-balanced `A₀B₀`-path systems `Q_i` decomposing `G* − G*[A, B]`.

The memoir's identity (4.3.11) `G*[A'] = G_glob[A'] = ⋃ Q_{i,A}` is `glob_eq`; the degree identity
`d_{G*}(x) = D − 2K⁴t_K = 2k` for `x ∈ V₀` (used for (4.3.15)) is `degree_gStar`.
The memoir's bound `e(Q_i) ≤ 3√ε n` is replaced by the bound on the number of paths that
Lemma 4.2.9 needs, `|Q_i| ≤ 4(εn²/k + 1) + εn`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph `G(J)` of a family of path systems. -/
def unionPS {ι : Type*} (J : ι → Finset (List V)) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ q, psAdj (J q) u v

noncomputable instance {ι : Type*} (J : ι → Finset (List V)) : DecidableRel (unionPS J).Adj :=
  Classical.decRel _

theorem rel_of_psAdj {R : V → V → Prop} {P : Finset (List V)} (hP : IsPathSys R P) {u v : V}
    (h : psAdj P u v) : R u v ∨ R v u := by
  obtain ⟨p, hp, h | h⟩ := h
  · exact Or.inl (rel_of_pair_infix (hP.chain p hp) h)
  · exact Or.inr (rel_of_pair_infix (hP.chain p hp) h)

theorem unionPS_adj {ι : Type*} {R : V → V → Prop} {J : ι → Finset (List V)}
    (hJ : ∀ q, IsPathSys R (J q)) {u v : V} : (unionPS J).Adj u v ↔ ∃ q, psAdj (J q) u v := by
  rw [unionPS, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨q, h⟩ | ⟨q, h⟩⟩
    · exact ⟨q, h⟩
    · exact ⟨q, h.symm⟩
  · rintro ⟨q, h⟩
    refine ⟨?_, Or.inl ⟨q, h⟩⟩
    obtain ⟨p, hp, h | h⟩ := h
    · exact ne_of_pair_infix ((hJ q).nodup p hp) h
    · exact (ne_of_pair_infix ((hJ q).nodup p hp) h).symm

/-- Degree in `G(J)` for edge-disjoint path systems. -/
theorem degree_unionPS {ι : Type*} [Fintype ι] [DecidableEq ι] {R : V → V → Prop}
    {J : ι → Finset (List V)} (hJ : ∀ q, IsPathSys R (J q))
    (hdisj : ∀ q q', q ≠ q' → ∀ u v, psAdj (J q) u v → ¬ psAdj (J q') u v)
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : ∀ u v, H.Adj u v ↔ ∃ q, psAdj (J q) u v)
    (x : V) : H.degree x = ∑ q, (psGraph (J q)).degree x := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have e : H.neighborFinset x = univ.biUnion fun q => (psGraph (J q)).neighborFinset x := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, mem_biUnion, mem_univ, true_and, hH,
      psGraph_adj_of_nodup (hJ _)]
  rw [e, card_biUnion]
  · exact sum_congr rfl fun q _ => SimpleGraph.card_neighborFinset_eq_degree _ _
  · intro q _ q' _ hqq'
    rw [Function.onFun, disjoint_left]
    intro w h h'
    rw [SimpleGraph.mem_neighborFinset, psGraph_adj_of_nodup (hJ _)] at h h'
    exact hdisj q q' hqq' x w h h'

theorem degree_sdiff_add {G H S : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel S.Adj] (hS : ∀ u v, S.Adj u v ↔ G.Adj u v ∧ ¬ H.Adj u v)
    (hHG : H ≤ G) (x : V) : S.degree x + H.degree x = G.degree x := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree, ← card_union_of_disjoint]
  · congr 1
    ext w
    simp only [mem_union, SimpleGraph.mem_neighborFinset, hS]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hHG h
    · intro h
      by_cases h' : H.Adj x w
      · exact Or.inr h'
      · exact Or.inl ⟨h, h'⟩
  · rw [disjoint_left]
    intro w h h'
    rw [SimpleGraph.mem_neighborFinset, hS] at h
    exact h.2 ((SimpleGraph.mem_neighborFinset _ _ _).1 h')

theorem orientPairs_lt {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {a b : V}
    (h : (a, b) ∈ orientPairs G X) : (Fintype.equivFin V a : ℕ) < Fintype.equivFin V b :=
  (mem_orientPairs.1 h).2

theorem IsPSDecomp.reindex {R : V → V → Prop} {E : Finset (V × V)} {X₀ : Finset V} {k L ts : ℕ}
    {Q : Fin k → Finset (V × V)} {P : Fin k → Finset (List V)} (h : IsPSDecomp R E X₀ k L ts Q P)
    (e : Fin k ≃ Fin k) : IsPSDecomp R E X₀ k L ts (fun s => Q (e s)) (fun s => P (e s)) := by
  refine ⟨fun s => h.part_sub (e s), fun p hp => ?_, fun s => h.size (e s), ?_,
    fun s => h.path (e s), fun s => h.inner (e s), fun s => h.edges (e s)⟩
  · obtain ⟨t, ht, hu⟩ := h.part p hp
    refine ⟨e.symm t, by simpa using ht, fun s hs => ?_⟩
    rw [← hu (e s) hs, Equiv.symm_apply_apply]
  · rw [← h.size_big]
    exact card_bij (fun s _ => e s) (fun s hs => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hs).2⟩)
      (fun _ _ _ _ h => e.injective h)
      (fun t ht => ⟨e.symm t, mem_filter.2 ⟨mem_univ _, by simpa using (mem_filter.1 ht).2⟩,
        by simp⟩)

theorem IsPSDecomp.card_le {R : V → V → Prop} {E : Finset (V × V)} {X₀ : Finset V} {k L ts : ℕ}
    {Q : Fin k → Finset (V × V)} {P : Fin k → Finset (List V)} (h : IsPSDecomp R E X₀ k L ts Q P)
    (hk : 0 < k) {M : ℝ} (hE : (#E : ℝ) ≤ M) (s : Fin k) : (#(Q s) : ℝ) ≤ M / k + 1 := by
  have hsum := sum_card_parts h.part_sub h.part
  have hL : k * L ≤ #E := by
    rw [← hsum]
    calc k * L = ∑ _s : Fin k, L := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ s, #(Q s) := sum_le_sum fun s _ => by rcases h.size s with h | h <;> omega
  have hs : #(Q s) ≤ L + 1 := by rcases h.size s with h | h <;> omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (L : ℝ) ≤ M / k := by
    rw [le_div_iff₀ hkR]
    have : ((k * L : ℕ) : ℝ) ≤ #E := by exact_mod_cast hL
    push_cast at this
    linarith
  have : (#(Q s) : ℝ) ≤ L + 1 := by exact_mod_cast hs
  linarith

set_option maxHeartbeats 4000000 in
/-- **Lemma 4.3.9 (a).** -/
theorem lemma_4_3_9a {G : SimpleGraph V} [DecidableRel G.Adj] {ε ε' ε₄ ε₀ : ℝ}
    {K D k tK : ℕ} {A A₀ B B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    {σA σB : V → V → Fin K × Fin K} {Z : Type*} [Fintype Z] [DecidableEq Z]
    (hB : IsBiFramework G ε ε' K D A A₀ B B₀)
    (hAcl : clusterUnion Acl = A) (hBcl : clusterUnion Bcl = B)
    (MA MB : Fin K × Fin K × Fin K × Fin K → Z → Finset (V × V))
    (PA PB : Fin K × Fin K × Fin K × Fin K → Z → Finset (List V))
    (hMA : ∀ τ z, MA τ z ⊆ orientPairs (bipSlice G (A₀ ∪ clusterUnion Acl) σA τ.1 τ.2.1) univ ∧
        IsPathSys G.Adj (PA τ z) ∧ (∀ p ∈ PA τ z, ∀ v ∈ p.tail.dropLast, v ∈ A₀) ∧
        ∀ u v, psAdj (PA τ z) u v ↔ (u, v) ∈ MA τ z ∨ (v, u) ∈ MA τ z)
    (hMB : ∀ τ z,
        MB τ z ⊆ orientPairs (bipSlice G (B₀ ∪ clusterUnion Bcl) σB τ.2.2.1 τ.2.2.2) univ ∧
        IsPathSys G.Adj (PB τ z) ∧ (∀ p ∈ PB τ z, ∀ v ∈ p.tail.dropLast, v ∈ B₀) ∧
        ∀ u v, psAdj (PB τ z) u v ↔ (u, v) ∈ MB τ z ∨ (v, u) ∈ MB τ z)
    (J : Fin K × Fin K × Fin K × Fin K → Z → Finset (List V))
    (hJ : ∀ τ z, IsPathSys G.Adj (J τ z) ∧
        IsBES A A₀ B B₀ Acl Bcl τ.1 τ.2.1 τ.2.2.1 τ.2.2.2 ε₀ (J τ z))
    (hJA : ∀ τ z u v, psAdj (PA τ z) u v → psAdj (J τ z) u v)
    (hJB : ∀ τ z u v, psAdj (PB τ z) u v → psAdj (J τ z) u v)
    (hJc : ∀ τ z u v, psAdj (J τ z) u v → psAdj (PA τ z) u v ∨ psAdj (PB τ z) u v ∨
        (u ∈ A₀ ∧ v ∈ Bcl τ.2.2.1) ∨ (v ∈ A₀ ∧ u ∈ Bcl τ.2.2.1) ∨
        (u ∈ B₀ ∧ v ∈ Acl τ.1) ∨ (v ∈ B₀ ∧ u ∈ Acl τ.1))
    (hJd : ∀ τ z τ' z', (τ, z) ≠ (τ', z') → ∀ u v, psAdj (J τ z) u v → ¬ psAdj (J τ' z') u v)
    {LgA LgB kst : ℕ} {QgA QgB : Fin k → Finset (V × V)} {PgA PgB : Fin k → Finset (List V)}
    (e : Fin k ≃ Fin k)
    (hgA : IsPSDecomp G.Adj (orientPairs G (A₀ ∪ clusterUnion Acl) \
        (univ : Finset ((Fin K × Fin K × Fin K × Fin K) × Z)).biUnion
          (fun q => MA q.1 q.2)) A₀ k LgA kst QgA PgA)
    (hgB : IsPSDecomp G.Adj (orientPairs G (B₀ ∪ clusterUnion Bcl) \
        (univ : Finset ((Fin K × Fin K × Fin K × Fin K) × Z)).biUnion
          (fun q => MB q.1 q.2)) B₀ k LgB kst QgB PgB)
    (hsz : ∀ s, #(QgA s) + #B₀ = #(QgB (e s)) + #A₀)
    (hdgA : ∀ v, edgeDeg (orientPairs G (A₀ ∪ clusterUnion Acl) \
        (univ : Finset ((Fin K × Fin K × Fin K × Fin K) × Z)).biUnion
          (fun q => MA q.1 q.2)) v ≤ K ^ 2 * ⌊13 * ε₄ * D / (K : ℝ) ^ 2⌋₊)
    (hdgB : ∀ v, edgeDeg (orientPairs G (B₀ ∪ clusterUnion Bcl) \
        (univ : Finset ((Fin K × Fin K × Fin K × Fin K) × Z)).biUnion
          (fun q => MB q.1 q.2)) v ≤ K ^ 2 * ⌊13 * ε₄ * D / (K : ℝ) ^ 2⌋₊)
    (hZ : Fintype.card Z = tK) (hDk : D = 2 * (K ^ 4 * tK + k)) (hk : 0 < k) (hK : 0 < K)
    (hε₄ : 0 ≤ ε₄) (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (hnum : 2 * (ε * (Fintype.card V : ℝ) ^ 2 / k + 1) + 2 * ε' * Fintype.card V +
      4 * ε * Fintype.card V + 13 * ε₄ * D < 2 * k) :
    ∃ Q : Fin k → Finset (List V),
      (∀ i, IsPathSys G.Adj (Q i) ∧ IsA0B0Sys A A₀ B B₀ (Q i) ∧
        IsBalanced (psGraph (Q i)) 2 A A₀ B B₀) ∧
      (∀ i u v, (u, v) ∈ QgA i ∨ (u, v) ∈ QgB (e i) → psAdj (Q i) u v) ∧
      (∀ i j, i ≠ j → ∀ u v, psAdj (Q i) u v → ¬ psAdj (Q j) u v) ∧
      (∀ i u v, psAdj (Q i) u v → ∀ τ z, ¬ psAdj (J τ z) u v) ∧
      (∀ u v, G.Adj u v → (∀ τ z, ¬ psAdj (J τ z) u v) →
        ¬ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) → ∃ i, psAdj (Q i) u v) ∧
      (∀ i u v, psAdj (Q i) u v → ¬ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))) ∧
      (∀ i, (#(Q i) : ℝ) ≤ 4 * (ε * (Fintype.card V : ℝ) ^ 2 / k + 1) +
        ε * Fintype.card V) ∧
      (∀ τ z u v, psAdj (J τ z) u v → ¬ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))) := by
  classical
  have hpart := hB.part
  have hdisjAB := hpart.disjoint_AB
  have nAB : ∀ v, v ∈ A ∪ A₀ → v ∈ B ∪ B₀ → False := fun v h1 h2 => disjoint_left.1 hdisjAB h1 h2
  have cm : ∀ {X Y : Finset V} {v : V}, v ∈ X ∪ Y → v ∈ Y ∪ X := fun h =>
    mem_union.2 (mem_union.1 h).symm
  have hAclA : ∀ i, Acl i ⊆ A := fun i v hv => hAcl ▸ mem_clusterUnion.2 ⟨i, hv⟩
  have hBclB : ∀ i, Bcl i ⊆ B := fun i v hv => hBcl ▸ mem_clusterUnion.2 ⟨i, hv⟩
  -- the graphs `G(J)` and `G*`
  have hJqP : ∀ q : (Fin K × Fin K × Fin K × Fin K) × Z, IsPathSys G.Adj (J q.1 q.2) :=
    fun q => (hJ q.1 q.2).1
  obtain ⟨GJ, hGJq⟩ : ∃ H : SimpleGraph V, ∀ u v, H.Adj u v ↔
      ∃ q : (Fin K × Fin K × Fin K × Fin K) × Z, psAdj (J q.1 q.2) u v :=
    ⟨unionPS fun q : (Fin K × Fin K × Fin K × Fin K) × Z => J q.1 q.2,
      fun u v => unionPS_adj hJqP⟩
  have hGJadj : ∀ u v, GJ.Adj u v ↔ ∃ τ z, psAdj (J τ z) u v := fun u v => by
    rw [hGJq]
    exact ⟨fun ⟨q, h⟩ => ⟨q.1, q.2, h⟩, fun ⟨τ, z, h⟩ => ⟨(τ, z), h⟩⟩
  obtain ⟨Gs, hGsGJ⟩ : ∃ S : SimpleGraph V, ∀ u v, S.Adj u v ↔ G.Adj u v ∧ ¬ GJ.Adj u v :=
    ⟨G \ GJ, fun u v => SimpleGraph.sdiff_adj G GJ u v⟩
  have hGsadj : ∀ u v, Gs.Adj u v ↔ G.Adj u v ∧ ¬ ∃ τ z, psAdj (J τ z) u v := fun u v => by
    rw [hGsGJ, hGJadj]
  have hGJG : GJ ≤ G := fun u v h => by
    obtain ⟨τ, z, h⟩ := (hGJadj u v).1 h
    rcases rel_of_psAdj (hJ τ z).1 h with h | h
    · exact h
    · exact h.symm
  -- locations of the `PA`, `PB` edges
  have hPAloc : ∀ τ z u v, psAdj (PA τ z) u v → u ∈ A ∪ A₀ ∧ v ∈ A ∪ A₀ := by
    intro τ z u v h
    have key : ∀ a b, (a, b) ∈ MA τ z → a ∈ A ∪ A₀ ∧ b ∈ A ∪ A₀ := by
      intro a b hab
      have := (bipSlice_adj.1 (mem_orientPairs.1 ((hMA τ z).1 hab)).1.2.2)
      rw [hAcl] at this
      exact ⟨cm this.2.1, cm this.2.2.1⟩
    rcases ((hMA τ z).2.2.2 u v).1 h with h | h
    · exact key u v h
    · exact (key v u h).symm
  have hPBloc : ∀ τ z u v, psAdj (PB τ z) u v → u ∈ B ∪ B₀ ∧ v ∈ B ∪ B₀ := by
    intro τ z u v h
    have key : ∀ a b, (a, b) ∈ MB τ z → a ∈ B ∪ B₀ ∧ b ∈ B ∪ B₀ := by
      intro a b hab
      have := (bipSlice_adj.1 (mem_orientPairs.1 ((hMB τ z).1 hab)).1.2.2)
      rw [hBcl] at this
      exact ⟨cm this.2.1, cm this.2.2.1⟩
    rcases ((hMB τ z).2.2.2 u v).1 h with h | h
    · exact key u v h
    · exact (key v u h).symm
  -- (4.3.11): `G*[A'] = G_glob[A']`
  have hglobA : orientPairs Gs (A ∪ A₀) = orientPairs G (A₀ ∪ clusterUnion Acl) \
      (univ : Finset ((Fin K × Fin K × Fin K × Fin K) × Z)).biUnion (fun q => MA q.1 q.2) := by
    ext p
    simp only [mem_sdiff, mem_biUnion, mem_univ, true_and, mem_orientPairs, hGsadj, hAcl]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      refine ⟨⟨⟨cm h1, cm h2, h3⟩, h5⟩, ?_⟩
      rintro ⟨q, hq⟩
      exact h4 ⟨q.1, q.2, hJA q.1 q.2 _ _ (((hMA q.1 q.2).2.2.2 _ _).2 (Or.inl hq))⟩
    · rintro ⟨⟨⟨h1, h2, h3⟩, h5⟩, h4⟩
      refine ⟨⟨cm h1, cm h2, h3, ?_⟩, h5⟩
      rintro ⟨τ, z, h⟩
      rcases hJc τ z _ _ h with h | h | h | h | h | h
      · rcases ((hMA τ z).2.2.2 _ _).1 h with h | h
        · exact h4 ⟨(τ, z), h⟩
        · have := orientPairs_lt ((hMA τ z).1 h)
          omega
      · exact nAB _ (cm h1) (hPBloc τ z _ _ h).1
      · exact nAB _ (cm h2) (mem_union_left _ (hBclB _ h.2))
      · exact nAB _ (cm h1) (mem_union_left _ (hBclB _ h.2))
      · exact nAB _ (cm h1) (mem_union_right _ h.1)
      · exact nAB _ (cm h2) (mem_union_right _ h.1)
  have hglobB : orientPairs Gs (B ∪ B₀) = orientPairs G (B₀ ∪ clusterUnion Bcl) \
      (univ : Finset ((Fin K × Fin K × Fin K × Fin K) × Z)).biUnion (fun q => MB q.1 q.2) := by
    ext p
    simp only [mem_sdiff, mem_biUnion, mem_univ, true_and, mem_orientPairs, hGsadj, hBcl]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      refine ⟨⟨⟨cm h1, cm h2, h3⟩, h5⟩, ?_⟩
      rintro ⟨q, hq⟩
      exact h4 ⟨q.1, q.2, hJB q.1 q.2 _ _ (((hMB q.1 q.2).2.2.2 _ _).2 (Or.inl hq))⟩
    · rintro ⟨⟨⟨h1, h2, h3⟩, h5⟩, h4⟩
      refine ⟨⟨cm h1, cm h2, h3, ?_⟩, h5⟩
      rintro ⟨τ, z, h⟩
      rcases hJc τ z _ _ h with h | h | h | h | h | h
      · exact nAB _ (hPAloc τ z _ _ h).1 (cm h1)
      · rcases ((hMB τ z).2.2.2 _ _).1 h with h | h
        · exact h4 ⟨(τ, z), h⟩
        · have := orientPairs_lt ((hMB τ z).1 h)
          omega
      · exact nAB _ (mem_union_right _ h.1) (cm h1)
      · exact nAB _ (mem_union_right _ h.1) (cm h2)
      · exact nAB _ (mem_union_left _ (hAclA _ h.2)) (cm h2)
      · exact nAB _ (mem_union_left _ (hAclA _ h.2)) (cm h1)
  rw [← hglobA] at hgA hdgA
  rw [← hglobB] at hgB hdgB
  have hgB' := hgB.reindex e
  -- degrees at `V₀`: `d_{G*}(x) = D − 2K⁴t_K = 2k`
  have hdeg : ∀ x ∈ A₀ ∪ B₀, Gs.degree x = 2 * k := by
    intro x hx
    have h1 := degree_sdiff_add hGsGJ hGJG x
    have h2 : GJ.degree x = ∑ q : (Fin K × Fin K × Fin K × Fin K) × Z,
        (psGraph (J q.1 q.2)).degree x := degree_unionPS hJqP
      (fun q q' hqq' u v h h' => hJd q.1 q.2 q'.1 q'.2 (by simpa using hqq') u v h h') hGJq x
    have h3 : ∑ q : (Fin K × Fin K × Fin K × Fin K) × Z, (psGraph (J q.1 q.2)).degree x =
        2 * (K ^ 4 * tK) := by
      rw [sum_congr rfl fun q _ => (hJ q.1 q.2).2.bal.b2 x hx]
      simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, hZ, smul_eq_mul]
      ring
    have h4 := hB.bal.b2 x hx
    have h5 : D = 2 * (K ^ 4 * tK) + 2 * k := by rw [hDk]; ring
    generalize K ^ 4 * tK = m at h3 h5
    omega
  have hno : ∀ x ∈ A₀, ∀ y ∈ B₀, ¬ Gs.Adj x y := fun x hx y hy h =>
    hB.noA0B0 x hx y hy ((hGsadj x y).1 h).1
  -- numerics
  have hpairsA : (#(orientPairs Gs (A ∪ A₀)) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
    have h1 : #(orientPairs Gs (A ∪ A₀)) ≤ #(orientPairs G (A ∪ A₀)) :=
      card_le_card fun p hp => by
        have := mem_orientPairs.1 hp
        exact mem_orientPairs.2 ⟨⟨this.1.1, this.1.2.1, ((hGsadj _ _).1 this.1.2.2).1⟩, this.2⟩
    have h2 := card_pairs_eq_two_mul (G := G) (A ∪ A₀)
    have h3 := hB.eA
    have : ((#(pairs G (A ∪ A₀) (A ∪ A₀)) : ℕ) : ℝ) = 2 * #(orientPairs G (A ∪ A₀)) := by
      rw [h2]; push_cast; ring
    have : (#(orientPairs Gs (A ∪ A₀)) : ℝ) ≤ #(orientPairs G (A ∪ A₀)) := by exact_mod_cast h1
    linarith
  have hpairsB : (#(orientPairs Gs (B ∪ B₀)) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
    have h1 : #(orientPairs Gs (B ∪ B₀)) ≤ #(orientPairs G (B ∪ B₀)) :=
      card_le_card fun p hp => by
        have := mem_orientPairs.1 hp
        exact mem_orientPairs.2 ⟨⟨this.1.1, this.1.2.1, ((hGsadj _ _).1 this.1.2.2).1⟩, this.2⟩
    have h2 := card_pairs_eq_two_mul (G := G) (B ∪ B₀)
    have h3 := hB.eB
    have : ((#(pairs G (B ∪ B₀) (B ∪ B₀)) : ℕ) : ℝ) = 2 * #(orientPairs G (B ∪ B₀)) := by
      rw [h2]; push_cast; ring
    have : (#(orientPairs Gs (B ∪ B₀)) : ℝ) ≤ #(orientPairs G (B ∪ B₀)) := by exact_mod_cast h1
    linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hM0 : 0 ≤ ε * (Fintype.card V : ℝ) ^ 2 / k + 1 := by positivity
  obtain ⟨c, hc_def⟩ : ∃ c : ℕ, c = ⌊ε * (Fintype.card V : ℝ) ^ 2 / k + 1⌋₊ := ⟨_, rfl⟩
  have hcR : (c : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 / k + 1 := hc_def ▸ Nat.floor_le hM0
  have hcA : ∀ i, #(QgA i) ≤ c := fun i => hc_def ▸ Nat.le_floor (hgA.card_le hk hpairsA i)
  have hcB : ∀ i, #(QgB (e i)) ≤ c := fun i => hc_def ▸ Nat.le_floor (hgB.card_le hk hpairsB (e i))
  obtain ⟨d, hd_def⟩ : ∃ d : ℕ, d = ⌊ε' * (Fintype.card V : ℝ)⌋₊ := ⟨_, rfl⟩
  have hdR : (d : ℝ) ≤ ε' * Fintype.card V := hd_def ▸ Nat.floor_le (by positivity)
  have hdA : ∀ v ∈ A, neighboursIn Gs (A ∪ A₀) v ≤ d := fun v hv => hd_def ▸ Nat.le_floor
    ((Nat.cast_le.2 (neighboursIn_mono_graph (fun _ _ h => ((hGsadj _ _).1 h).1) _ v)).trans
      (hB.intA v hv))
  have hdB : ∀ v ∈ B, neighboursIn Gs (B ∪ B₀) v ≤ d := fun v hv => hd_def ▸ Nat.le_floor
    ((Nat.cast_le.2 (neighboursIn_mono_graph (fun _ _ h => ((hGsadj _ _).1 h).1) _ v)).trans
      (hB.intB v hv))
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := pow_pos (by exact_mod_cast hK) 2
  have hKr : ((K ^ 2 * ⌊13 * ε₄ * D / (K : ℝ) ^ 2⌋₊ : ℕ) : ℝ) ≤ 13 * ε₄ * D := by
    push_cast
    have h1 : (⌊13 * ε₄ * D / (K : ℝ) ^ 2⌋₊ : ℝ) ≤ 13 * ε₄ * D / (K : ℝ) ^ 2 :=
      Nat.floor_le (by positivity)
    have := mul_le_mul_of_nonneg_left h1 hK2.le
    rwa [mul_div_cancel₀ _ hK2.ne'] at this
  have hsmall := hB.small
  push_cast at hsmall
  have hA0R : (0 : ℝ) ≤ #A₀ := Nat.cast_nonneg _
  have hB0R : (0 : ℝ) ≤ #B₀ := Nat.cast_nonneg _
  have hglobdeg : ∀ {X X₀ : Finset V}, (∀ v, edgeDeg (orientPairs Gs (X ∪ X₀)) v ≤
      K ^ 2 * ⌊13 * ε₄ * D / (K : ℝ) ^ 2⌋₊) → ∀ x ∈ X₀, ∀ a : ℕ, (a : ℝ) ≤ ε * Fintype.card V →
      neighboursIn Gs (X ∪ X₀) x + 2 * c + 2 * d + 4 * a < 2 * k := by
    intro X X₀ hdg x hx a ha
    have h1 := edgeDeg_orientPairs_eq Gs (mem_union_right X hx)
    have h2 := hdg x
    rw [h1] at h2
    have h3 : (neighboursIn Gs (X ∪ X₀) x : ℝ) ≤ 13 * ε₄ * D :=
      (Nat.cast_le.2 h2).trans hKr
    have : ((neighboursIn Gs (X ∪ X₀) x + 2 * c + 2 * d + 4 * a : ℕ) : ℝ) < 2 * k := by
      push_cast
      linarith
    exact_mod_cast this
  obtain ⟨Q, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6⟩ := cover_439 Gs hpart hB.card_eq hno hdeg hgA hgB'
    hsz hcA hcB hdA hdB
    (fun x hx => hglobdeg hdgA x hx #A₀ (by linarith))
    (fun y hy => hglobdeg hdgB y hy #B₀ (by linarith))
  have hGsG : ∀ u v, Gs.Adj u v → G.Adj u v := fun u v h => ((hGsadj u v).1 h).1
  refine ⟨Q, fun i => ⟨(hQ1 i).1.mono fun u v h => hGsG u v h, (hQ1 i).2⟩, hQ2, hQ3,
    fun i u v h τ z hJ' => ?_, fun u v hadj hnJ hAB => hQ4 u v ((hGsadj u v).2 ⟨hadj,
      fun ⟨τ, z, h⟩ => hnJ τ z h⟩) hAB, hQ5, fun i => ?_, ?_⟩
  · have := rel_of_psAdj (hQ1 i).1 h
    rcases this with h | h
    · exact ((hGsadj u v).1 h).2 ⟨τ, z, hJ'⟩
    · exact ((hGsadj u v).1 h.symm).2 ⟨τ, z, hJ'⟩
  · have h1 : ((#(Q i) : ℕ) : ℝ) ≤ ((2 * (#(QgA i) + #(QgB (e i))) + #A₀ + #B₀ : ℕ) : ℝ) := by
      exact_mod_cast hQ6 i
    have h2 : (#(QgA i) : ℝ) ≤ c := by exact_mod_cast hcA i
    have h3 : (#(QgB (e i)) : ℝ) ≤ c := by exact_mod_cast hcB i
    push_cast at h1
    linarith
  · intro τ z u v h hAB
    rcases hJc τ z u v h with h | h | h | h | h | h <;> rcases hAB with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact nAB v (hPAloc τ z u v h).2 (mem_union_left _ hv)
    · exact nAB u (hPAloc τ z u v h).1 (mem_union_left _ hu)
    · exact nAB u (mem_union_left _ hu) (hPBloc τ z u v h).1
    · exact nAB v (mem_union_left _ hv) (hPBloc τ z u v h).2
    · exact disjoint_left.1 hpart.1 hu h.1
    · exact nAB u (mem_union_right _ h.1) (mem_union_left _ hu)
    · exact nAB v (mem_union_right _ h.1) (mem_union_left _ hv)
    · exact disjoint_left.1 hpart.1 hv h.1
    · exact nAB u (mem_union_left _ hu) (mem_union_right _ h.1)
    · exact disjoint_left.1 hpart.2.1 hu h.1
    · exact disjoint_left.1 hpart.2.1 hv h.1
    · exact nAB v (mem_union_left _ hv) (mem_union_right _ h.1)

end CKLOT
