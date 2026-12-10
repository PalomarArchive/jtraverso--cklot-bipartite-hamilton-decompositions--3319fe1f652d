/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipComponents
public import CKLOTBipartite.BipFramework
public import CKLOTBipartite.BipMatchings

/-!
# Lemma 4.2.7: balanced `A₀B₀`-path systems covering `G[A₀, B₀]`

Given an `(ε, ε', K, D)`-weak framework `(F, G, A, A₀, B, B₀)` with `b ≤ a` (`a = |A₀|`,
`b = |B₀|`), `14(a + b) ≤ D` and `2ε'n ≤ D`, there are `r* = a + b` (`≤ εn` by (WF4))
edge-disjoint `2`-balanced `A₀B₀`-path systems `Q₀, …, Q_{r*-1}` in `G`, each with at most
`3(a + b)` paths, covering all edges of `G[A₀, B₀]` and containing no `AB`-edge
(`lemma_4_2_7`).

Proof as in the memoir: `M'ᵢ` are the colour classes of a proper edge colouring of `G[A₀, B₀]`
with `a + b` colours, `M''ᵢ` are `a − b` edges of distinct colour classes of an equitable colouring
of `G[A']` with `⌊D/2⌋ + 1` colours (`many_big_classes`); `M'ᵢ ∪ M''ᵢ` is a path system
(`compSys_spec`) which is extended by pendant edges (`exists_pendant_extension`) avoiding the
edges of the earlier systems (`exists_good_step`, `exists_good_family`). Balance is checked in the
graph form `IsBalanced (psGraph Qᵢ) 2` via the edges inside `A'` (exactly `M''ᵢ`) and inside `B'`
(none): `isBalanced_psGraph_of_inside`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-! ### Edges of `M' ∪ M''` -/

theorem pair_infix_pair {a b x y : V} (h : [a, b] <:+: [x, y]) : a = x ∧ b = y := by
  rcases pair_infix_cons.1 h with ⟨rfl, h'⟩ | h'
  · exact ⟨rfl, (Option.some_inj.1 h').symm⟩
  · have := h'.sublist.length_le; simp at this

theorem not_pair_infix_short {a b : V} {l : List V} (hl : l.length ≤ 1) : ¬ [a, b] <:+: l := by
  intro h; have := h.sublist.length_le; simp at this; omega

theorem compPath_edge {M₁ : Finset (V × V)}
    (hM₁ : ∀ e ∈ M₁, ∀ e' ∈ M₁, e ≠ e' → e.1 ≠ e'.1 ∧ e.2 ≠ e'.2) {e : V × V} {u v : V}
    (h : [u, v] <:+: compPath M₁ e) : (v, u) ∈ M₁ ∨ (u, v) ∈ M₁ ∨ (u, v) = e := by
  unfold compPath at h
  rcases pair_infix_append.1 h with h1 | h1 | ⟨h1, h2⟩
  · rcases pair_infix_append.1 h1 with h3 | h3 | ⟨h3, h4⟩
    · exact absurd h3 (not_pair_infix_short (length_partnerList_le hM₁ _))
    · obtain ⟨rfl, rfl⟩ := pair_infix_pair h3
      exact Or.inr (Or.inr rfl)
    · have hu := mem_partnerList.1 (List.mem_of_mem_getLast? h3)
      have hv : e.1 = v := Option.some_inj.1 h4
      subst hv
      exact Or.inl hu
  · exact absurd h1 (not_pair_infix_short (length_partnerList_le hM₁ _))
  · have hv := mem_partnerList.1 (List.mem_of_mem_head? h2)
    rw [List.getLast?_append] at h1
    have hu : e.2 = u := by simpa using h1
    subst hu
    exact Or.inr (Or.inl hv)

theorem compSys_edge {M₁ M₂ : Finset (V × V)}
    (hM₁ : ∀ e ∈ M₁, ∀ e' ∈ M₁, e ≠ e' → e.1 ≠ e'.1 ∧ e.2 ≠ e'.2) {p : List V}
    (hp : p ∈ compSys M₁ M₂) {u v : V} (h : [u, v] <:+: p) :
    (v, u) ∈ M₁ ∨ (u, v) ∈ M₁ ∨ (u, v) ∈ M₂ := by
  rcases mem_union.1 hp with hp | hp
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hp
    rcases compPath_edge hM₁ h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (h ▸ he))
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hp
    obtain ⟨rfl, rfl⟩ := pair_infix_pair h
    exact Or.inr (Or.inl (mem_filter.1 he).1)

theorem compSys_M₂ {M₁ M₂ : Finset (V × V)} {e : V × V} (he : e ∈ M₂) :
    ∃ p ∈ compSys M₁ M₂, [e.1, e.2] <:+: p :=
  ⟨compPath M₁ e, mem_union_left _ (mem_image_of_mem _ he), by
    unfold compPath; exact List.infix_append _ _ _⟩

theorem partnerList_eq {M₁ : Finset (V × V)}
    (hM₁ : ∀ e ∈ M₁, ∀ e' ∈ M₁, e ≠ e' → e.1 ≠ e'.1 ∧ e.2 ≠ e'.2) {x y : V} (h : (x, y) ∈ M₁) :
    partnerList M₁ x = [y] := by
  have hy := mem_partnerList.2 h
  have hl := length_partnerList_le hM₁ x
  generalize partnerList M₁ x = L at hy hl ⊢
  match L, hl with
  | [], _ => simp at hy
  | [z], _ => simp at hy; rw [hy]

theorem compSys_M₁ {M₁ M₂ : Finset (V × V)}
    (hM₁ : ∀ e ∈ M₁, ∀ e' ∈ M₁, e ≠ e' → e.1 ≠ e'.1 ∧ e.2 ≠ e'.2) {x y : V} (h : (x, y) ∈ M₁) :
    ∃ p ∈ compSys M₁ M₂, [x, y] <:+: p ∨ [y, x] <:+: p := by
  by_cases hx : x ∈ bipPairVerts M₂
  · obtain ⟨e, he, hxe | hxe⟩ := mem_bipPairVerts.1 hx
    · refine ⟨compPath M₁ e, mem_union_left _ (mem_image_of_mem _ he), Or.inr ?_⟩
      unfold compPath
      rw [← hxe, partnerList_eq hM₁ h]
      exact ⟨[], e.2 :: partnerList M₁ e.2, by simp⟩
    · refine ⟨compPath M₁ e, mem_union_left _ (mem_image_of_mem _ he), Or.inl ?_⟩
      unfold compPath
      rw [← hxe, partnerList_eq hM₁ h]
      exact ⟨partnerList M₁ e.1 ++ [e.1], [], by simp⟩
  · exact ⟨[x, y], mem_union_right _ (mem_image.2 ⟨(x, y), mem_filter.2 ⟨h, hx⟩, rfl⟩),
      Or.inl List.infix_rfl⟩

theorem card_pairVerts_le (M : Finset (V × V)) : #(bipPairVerts M) ≤ 2 * #M := by
  unfold bipPairVerts
  refine (card_biUnion_le).trans ?_
  calc ∑ e ∈ M, #({e.1, e.2} : Finset V) ≤ ∑ _e ∈ M, 2 := sum_le_sum fun e _ => card_le_two
    _ = 2 * #M := by rw [sum_const, smul_eq_mul, mul_comm]

/-! ### The partition index -/

section Part

variable {A A₀ B B₀ : Finset V}

/-- `0, 1, 2, 3` for `A, A₀, B, B₀`. -/
noncomputable def pidx (A A₀ B : Finset V) (v : V) : ℕ :=
  if v ∈ A then 0 else if v ∈ A₀ then 1 else if v ∈ B then 2 else 3

variable [Fintype V] (hP : IsPart4 A A₀ B B₀)
include hP

theorem pidx_A {v : V} (h : v ∈ A) : pidx A A₀ B v = 0 := by simp [pidx, h]

theorem pidx_A0 {v : V} (h : v ∈ A₀) : pidx A A₀ B v = 1 := by
  have : v ∉ A := fun h' => disjoint_left.1 hP.1 h' h
  simp [pidx, h, this]

theorem not_mem_AA0_of_B' {v : V} (h : v ∈ B ∪ B₀) : v ∉ A ∪ A₀ := by
  rw [← hP.compl_eq] at h; exact mem_compl.1 h

theorem pidx_B {v : V} (h : v ∈ B) : pidx A A₀ B v = 2 := by
  have h' := not_mem_AA0_of_B' hP (mem_union_left _ h)
  simp only [mem_union, not_or] at h'
  simp [pidx, h, h'.1, h'.2]

theorem pidx_B0 {v : V} (h : v ∈ B₀) : pidx A A₀ B v = 3 := by
  have h' := not_mem_AA0_of_B' hP (mem_union_right _ h)
  simp only [mem_union, not_or] at h'
  have : v ∉ B := fun h'' => disjoint_left.1 hP.2.1 h'' h
  simp [pidx, h'.1, h'.2, this]

theorem pidx_cases (v : V) : v ∈ A ∨ v ∈ A₀ ∨ v ∈ B ∨ v ∈ B₀ := by
  by_cases h : v ∈ A ∪ A₀
  · rcases mem_union.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have : v ∈ B ∪ B₀ := hP.compl_eq ▸ mem_compl.2 h
    rcases mem_union.1 this with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem pidx_X {v : V} (h : v ∈ A ∪ A₀) : pidx A A₀ B v ≤ 1 := by
  rcases mem_union.1 h with h | h
  · rw [pidx_A hP h]; omega
  · rw [pidx_A0 hP h]

theorem pidx_Y {v : V} (h : v ∈ B ∪ B₀) : 2 ≤ pidx A A₀ B v := by
  rcases mem_union.1 h with h | h
  · rw [pidx_B hP h]
  · rw [pidx_B0 hP h]; omega

theorem pidx_W {v : V} (h : v ∈ A₀ ∪ B₀) : pidx A A₀ B v = 1 ∨ pidx A A₀ B v = 3 := by
  rcases mem_union.1 h with h | h
  · exact Or.inl (pidx_A0 hP h)
  · exact Or.inr (pidx_B0 hP h)

theorem pidx_AB {v : V} (h : v ∈ A ∪ B) : pidx A A₀ B v = 0 ∨ pidx A A₀ B v = 2 := by
  rcases mem_union.1 h with h | h
  · exact Or.inl (pidx_A hP h)
  · exact Or.inr (pidx_B hP h)

theorem mem_A_of_pidx {v : V} (h : pidx A A₀ B v = 0) : v ∈ A := by
  rcases pidx_cases hP v with h' | h' | h' | h'
  · exact h'
  · rw [pidx_A0 hP h'] at h; omega
  · rw [pidx_B hP h'] at h; omega
  · rw [pidx_B0 hP h'] at h; omega

theorem mem_B_of_pidx {v : V} (h : pidx A A₀ B v = 2) : v ∈ B := by
  rcases pidx_cases hP v with h' | h' | h' | h'
  · rw [pidx_A hP h'] at h; omega
  · rw [pidx_A0 hP h'] at h; omega
  · exact h'
  · rw [pidx_B0 hP h'] at h; omega

end Part

/-! ### Balance of a path system from its edges inside `A'` and `B'` -/

section Bal

variable [Fintype V] {R : V → V → Prop} {A A₀ B B₀ : Finset V} {P : Finset (List V)}

theorem degree_psGraph_V0 (hpart : IsPart4 A A₀ B B₀) (hP : IsPathSys R P)
    (hQ : IsA0B0Sys A A₀ B B₀ P) : ∀ v ∈ A₀ ∪ B₀, (psGraph P).degree v = 2 := by
  intro v hv
  obtain ⟨p, hp, hvp⟩ := hQ.cover v hv
  have hW := pidx_W hpart hv
  rcases mem_iff_head_last_inner.1 hvp with h | h | h
  · have := pidx_AB hpart (hQ.head_mem p hp v h); omega
  · have := pidx_AB hpart (hQ.last_mem p hp v h); omega
  · exact degree_psGraph_inner hP hp h

theorem isBalanced_psGraph_of_inside (hpart : IsPart4 A A₀ B B₀) (hP : IsPathSys R P)
    (hQ : IsA0B0Sys A A₀ B B₀ P) (hAB : #A = #B) (M : Finset (V × V))
    (hM : ∀ e ∈ M, e.1 ∈ A ∪ A₀ ∧ e.2 ∈ A ∪ A₀ ∧ psAdj P e.1 e.2)
    (hMs : ∀ e ∈ M, e.swap ∉ M)
    (hin : ∀ u v, u ∈ A ∪ A₀ → v ∈ A ∪ A₀ → psAdj P u v → (u, v) ∈ M ∨ (v, u) ∈ M)
    (hBB : ∀ u v, u ∈ B ∪ B₀ → v ∈ B ∪ B₀ → ¬ psAdj P u v) (hcard : #M + #B₀ = #A₀) :
    IsBalanced (psGraph P) 2 A A₀ B B₀ := by
  refine ⟨?_, degree_psGraph_V0 hpart hP hQ⟩
  have h1 : pairs (psGraph P) (A ∪ A₀) (A ∪ A₀) = M ∪ M.image Prod.swap := by
    ext p
    rw [mem_pairs, mem_union (s := M), mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [psGraph_adj_of_nodup hP] at h3
      rcases hin _ _ h1 h2 h3 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨_, h, rfl⟩
    · rintro (h | ⟨q, hq, rfl⟩)
      · have := hM p h
        exact ⟨this.1, this.2.1, (psGraph_adj_of_nodup hP).2 this.2.2⟩
      · have := hM q hq
        exact ⟨this.2.1, this.1, (psGraph_adj_of_nodup hP).2 this.2.2.symm⟩
  have h2 : pairs (psGraph P) (B ∪ B₀) (B ∪ B₀) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_pairs, psGraph_adj_of_nodup hP] at hp
    exact hBB _ _ hp.1 hp.2.1 hp.2.2
  have hdisj : Disjoint M (M.image Prod.swap) := by
    rw [disjoint_left]
    intro e he he'
    obtain ⟨q, hq, rfl⟩ := mem_image.1 he'
    exact hMs q hq (by simpa using he)
  rw [h1, h2, card_union_of_disjoint hdisj, card_image_of_injective _ Prod.swap_injective,
    card_union_of_disjoint hpart.1, card_union_of_disjoint hpart.2.1, card_empty]
  push_cast
  have : (#M : ℤ) + #B₀ = #A₀ := by exact_mod_cast hcard
  have : (#A : ℤ) = #B := by exact_mod_cast hAB
  linarith

end Bal

/-! ### The matchings `M'ᵢ`, `M''ᵢ` -/

section Lemma427

variable [Fintype V] {F G : SimpleGraph V} [DecidableRel F.Adj] [DecidableRel G.Adj]
  {ε ε' : ℝ} {K D : ℕ} {A A₀ B B₀ : Finset V}

/-- The matchings of the proof of Lemma 4.2.7. -/
theorem exists_427_matchings (hW : IsWeakFramework F G ε ε' K D A A₀ B B₀)
    (hba : #B₀ ≤ #A₀) (hD : 4 * (#A₀ + #B₀) ≤ D) (hD' : 2 * ε' * Fintype.card V ≤ D) :
    ∃ M₁ M₂ : ℕ → Finset (V × V),
      (∀ i < #A₀ + #B₀, CompHyp G A A₀ B B₀ (M₁ i) (M₂ i) ∧ #(M₂ i) = #A₀ - #B₀) ∧
      (∀ x ∈ A₀, ∀ y ∈ B₀, G.Adj x y → ∃ i < #A₀ + #B₀, (x, y) ∈ M₁ i) ∧
      (∀ i j, ∀ e, e ∈ M₁ i → e ∈ M₁ j → i = j) ∧
      (∀ i < #A₀ + #B₀, ∀ j < #A₀ + #B₀, ∀ e, e ∈ M₂ i → e ∈ M₂ j → i = j) ∧
      (∀ i j, ∀ e, e ∈ M₂ i → e.swap ∉ M₂ j) := by
  have hP := hW.part
  set R := #A₀ + #B₀ with hR
  have hd01 : Disjoint A₀ B₀ := by
    rw [disjoint_left]; intro v h1 h2
    exact not_mem_AA0_of_B' hP (mem_union_right _ h2) (mem_union_right _ h1)
  -- `M'`: a proper colouring of `G[A₀, B₀]` with `R` colours
  have hdeg₁ : ∀ v, edgeDeg (pairs G A₀ B₀) v ≤ R - 1 := by
    intro v
    refine (edgeDeg_pairs_le G v).trans ?_
    by_cases h1 : v ∈ A₀
    · have h2 : v ∉ B₀ := fun h => disjoint_left.1 hd01 h1 h
      have := card_pos.2 ⟨v, h1⟩
      simp only [h1, h2, ↓reduceIte]; omega
    · by_cases h2 : v ∈ B₀
      · have := card_pos.2 ⟨v, h2⟩
        simp only [h1, h2, ↓reduceIte]; omega
      · simp [h1, h2]
  obtain ⟨c₁, hc₁lt, hc₁m, -⟩ := exists_equitable_matchCol hd01 (E := pairs G A₀ B₀)
    (fun p hp => ⟨((mem_pairs G).1 hp).1, ((mem_pairs G).1 hp).2.1⟩) hdeg₁
  -- `M''`: an equitable colouring of `G[A']`
  set X := A ∪ A₀ with hX
  have hdeg₂ : ∀ v, edgeDeg (orientPairs G X) v ≤ D / 2 := by
    intro v
    by_cases hv : v ∈ X
    · refine (edgeDeg_orientPairs_le X v).trans ?_
      rcases mem_union.1 hv with h | h
      · have h1 : (neighboursIn G X v : ℝ) ≤ ε' * Fintype.card V :=
          (Nat.cast_le.2 (neighboursIn_mono_graph hW.le X v)).trans (hW.intA v h)
        have : ((2 * neighboursIn G X v : ℕ) : ℝ) ≤ D := by push_cast; linarith
        have : 2 * neighboursIn G X v ≤ D := by exact_mod_cast this
        omega
      · have h1 : 2 * neighboursIn G X v ≤ G.degree v := hW.halfA v hv
        rw [hW.bal.b2 v (mem_union_left _ h)] at h1
        omega
    · rw [edgeDeg_orientPairs_of_not_mem hv]; omega
  obtain ⟨c₂, hc₂lt, hc₂m, hc₂eq⟩ := exists_equitable_matchCol_gen (E := orientPairs G X)
    (fun p hp => orientPairs_ne hp) (fun p hp q hq h => orientPairs_orient hp hq h) hdeg₂
  set t := #A₀ - #B₀ with ht
  set k := D / 2 + 1 with hk
  have hsum := card_eq_sum_cls hc₂lt
  have hm : t * (k - 1) ≤ #(orientPairs G X) := by
    have hb1 := hW.bal.b1
    have h2 := card_pairs_eq_two_mul (G := G) X
    rw [card_union_of_disjoint hP.1, card_union_of_disjoint hP.2.1] at hb1
    push_cast at hb1
    have hAB : (#A : ℤ) = #B := by exact_mod_cast hW.card_eq
    have hpB : (0 : ℤ) ≤ #(pairs G (B ∪ B₀) (B ∪ B₀)) := by positivity
    have key : ((t * D : ℕ) : ℤ) ≤ #(pairs G X X) := by
      rw [ht]
      push_cast [Nat.cast_sub hba]
      nlinarith
    have key' : t * D ≤ #(pairs G X X) := by exact_mod_cast key
    have e1 : k - 1 = D / 2 := by rw [hk, Nat.add_sub_cancel]
    have : 2 * (t * (k - 1)) ≤ 2 * #(orientPairs G X) := by
      calc 2 * (t * (k - 1)) = t * (2 * (D / 2)) := by rw [e1]; ring
        _ ≤ t * D := Nat.mul_le_mul_left t (Nat.mul_div_le D 2)
        _ ≤ #(pairs G X X) := key'
        _ = 2 * #(orientPairs G X) := h2
    exact Nat.le_of_mul_le_mul_left this (by norm_num)
  have hkR : t + R ≤ k := by omega
  have hbig := many_big_classes (fun i => #(cls (orientPairs G X) c₂ i)) hc₂eq hsum.symm hm hkR
  obtain ⟨Big', hBsub, hBcard⟩ := exists_subset_card_eq hbig
  let σ : ℕ → ℕ := fun i => if h : i < R then Big'.orderEmbOfFin hBcard ⟨i, h⟩ else 0
  have hσmem : ∀ i < R, σ i ∈ Big' := fun i h => by
    simp only [σ, h, dif_pos]; exact orderEmbOfFin_mem _ _ _
  have hσinj : ∀ i < R, ∀ j < R, σ i = σ j → i = j := by
    intro i hi j hj h
    simp only [σ, hi, hj, dif_pos] at h
    have := (Big'.orderEmbOfFin hBcard).injective h
    exact congrArg Fin.val this
  have hbigσ : ∀ i < R, t ≤ #(cls (orientPairs G X) c₂ (σ i)) := fun i h =>
    (mem_filter.1 (hBsub (hσmem i h))).2
  have hex : ∀ i, ∃ M ⊆ cls (orientPairs G X) c₂ (σ i), i < R → #M = t := by
    intro i
    by_cases h : i < R
    · obtain ⟨M, h1, h2⟩ := exists_subset_card_eq (hbigσ i h)
      exact ⟨M, h1, fun _ => h2⟩
    · exact ⟨∅, empty_subset _, fun h' => absurd h' h⟩
  choose M₂ hM₂sub hM₂card using hex
  refine ⟨fun i => cls (pairs G A₀ B₀) c₁ i, M₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨⟨hP, ?_, ?_, ?_, ?_⟩, hM₂card i hi⟩
    · intro e he
      exact (mem_pairs G).1 (mem_cls.1 he).1
    · intro e he e' he' hne
      exact hc₁m e (mem_cls.1 he).1 e' (mem_cls.1 he').1
        ((mem_cls.1 he).2.trans (mem_cls.1 he').2.symm) hne
    · intro e he
      exact (mem_orientPairs.1 (mem_cls.1 (hM₂sub i he)).1).1
    · intro e he e' he' hne
      exact hc₂m e (mem_cls.1 (hM₂sub i he)).1 e' (mem_cls.1 (hM₂sub i he')).1
        ((mem_cls.1 (hM₂sub i he)).2.trans (mem_cls.1 (hM₂sub i he')).2.symm) hne
  · intro x hx y hy hxy
    have hp : (x, y) ∈ pairs G A₀ B₀ := (mem_pairs G).2 ⟨hx, hy, hxy⟩
    have h1 := hc₁lt _ hp
    have : 0 < #A₀ := card_pos.2 ⟨x, hx⟩
    exact ⟨c₁ (x, y), by omega, mem_cls.2 ⟨hp, rfl⟩⟩
  · intro i j e hi hj
    exact (mem_cls.1 hi).2.symm.trans (mem_cls.1 hj).2
  · intro i hi j hj e h1 h2
    exact hσinj i hi j hj
      ((mem_cls.1 (hM₂sub i h1)).2.symm.trans (mem_cls.1 (hM₂sub j h2)).2)
  · intro i j e h1 h2
    exact swap_not_mem_orientPairs (mem_cls.1 (hM₂sub i h1)).1 (mem_cls.1 (hM₂sub j h2)).1

/-- Pendant edges `x w`: `x ∈ A₀, w ∈ B` or `x ∈ B₀, w ∈ A`. -/
def IsPend (A A₀ B B₀ : Finset V) (x w : V) : Prop := (x ∈ A₀ ∧ w ∈ B) ∨ (x ∈ B₀ ∧ w ∈ A)

/-- A pendant edge of the `i`-th system avoiding the earlier systems. -/
def POK (A A₀ B B₀ : Finset V) (Q : ℕ → Finset (List V)) (i : ℕ) (x w : V) : Prop :=
  x ∈ A₀ ∪ B₀ ∧ IsPend A A₀ B B₀ x w ∧ ∀ j < i, ¬ psAdj (Q j) x w

/-- An edge of `M' ∪ M''`. -/
def MEdge (M₁ M₂ : Finset (V × V)) (u v : V) : Prop :=
  (u, v) ∈ M₁ ∨ (v, u) ∈ M₁ ∨ (u, v) ∈ M₂ ∨ (v, u) ∈ M₂

theorem MEdge.symm {M₁ M₂ : Finset (V × V)} {u v : V} (h : MEdge M₁ M₂ u v) :
    MEdge M₁ M₂ v u := by
  unfold MEdge at *; tauto

/-- The invariant of the inductive construction in Lemma 4.2.7. -/
def Good427 (G : SimpleGraph V) (A A₀ B B₀ : Finset V) (M : Finset (List V))
    (Q : ℕ → Finset (List V)) (i : ℕ) (P : Finset (List V)) : Prop :=
  IsPathSys G.Adj P ∧ IsA0B0Sys A A₀ B B₀ P ∧ (∀ p ∈ M, ∃ p' ∈ P, p <:+: p') ∧
  (∀ p' ∈ P, ∀ u v, [u, v] <:+: p' → psAdj M u v ∨ POK A A₀ B B₀ Q i u v ∨
    POK A A₀ B B₀ Q i v u) ∧
  #P ≤ #M + #(A₀ ∪ B₀)

theorem Good427.congr {M P : Finset (List V)} {Q Q' : ℕ → Finset (List V)} {i : ℕ}
    (h : Good427 G A A₀ B B₀ M Q i P) (hQ : ∀ j < i, Q' j = Q j) :
    Good427 G A A₀ B B₀ M Q' i P := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, fun p' hp' u v huv => ?_, h5⟩
  rcases h4 p' hp' u v huv with h | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨a, b, fun j hj => by rw [hQ j hj]; exact c j hj⟩)
  · exact Or.inr (Or.inr ⟨a, b, fun j hj => by rw [hQ j hj]; exact c j hj⟩)

omit [DecidableRel F.Adj] in
theorem neighboursIn_eq_card_filter_adj (X : Finset V) (x : V) :
    neighboursIn G X x = #(X.filter (G.Adj x)) := by
  unfold neighboursIn; congr 1; ext w; simp [SimpleGraph.mem_neighborFinset, and_comm]

/-- One step: pendant extension avoiding the edges of the earlier systems. -/
theorem exists_good_step (hpart : IsPart4 A A₀ B B₀) {M : Finset (List V)}
    (hM : IsPathSys G.Adj M) (hMin : ∀ p ∈ M, ∀ v ∈ p.tail.dropLast, v ∈ A₀ ∪ B₀)
    (Q : ℕ → Finset (List V)) (i : ℕ) (hQ : ∀ j < i, IsPathSys G.Adj (Q j)) (U : Finset V)
    (hU : ∀ p ∈ M, ∀ w ∈ p, w ∈ A ∪ B → w ∈ U)
    (hsA : ∀ x ∈ A₀, 2 * #(A₀ ∪ B₀) + 2 * i + #U ≤ neighboursIn G B x)
    (hsB : ∀ y ∈ B₀, 2 * #(A₀ ∪ B₀) + 2 * i + #U ≤ neighboursIn G A y) :
    ∃ P, Good427 G A A₀ B B₀ M Q i P := by
  classical
  let side : V → Finset V := fun x => if x ∈ A₀ then B else A
  let Cand : V → Finset V := fun x => (side x).filter fun w =>
    G.Adj x w ∧ (∀ j < i, ¬ psAdj (Q j) x w) ∧ w ∉ U
  have hsize : ∀ x ∈ A₀ ∪ B₀, 2 * #(A₀ ∪ B₀) ≤ #(Cand x) := by
    intro x hx
    set Nb := (range i).biUnion fun j => (psGraph (Q j)).neighborFinset x
    have hNb : #Nb ≤ 2 * i := by
      refine card_biUnion_le.trans ?_
      calc ∑ j ∈ range i, #((psGraph (Q j)).neighborFinset x) ≤ ∑ _j ∈ range i, 2 := by
            refine sum_le_sum fun j hj => ?_
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            exact degree_psGraph_le_two (hQ j (mem_range.1 hj)) x
        _ = 2 * i := by rw [sum_const, card_range, smul_eq_mul, mul_comm]
    have hsub : (side x).filter (G.Adj x) ⊆ Cand x ∪ Nb ∪ U := by
      intro w hw
      rw [mem_filter] at hw
      by_cases h1 : ∀ j < i, ¬ psAdj (Q j) x w
      · by_cases h2 : w ∈ U
        · exact mem_union_right _ h2
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hw.1, hw.2, h1, h2⟩))
      · push Not at h1
        obtain ⟨j, hj, hadj⟩ := h1
        refine mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨j, mem_range.2 hj, ?_⟩))
        rw [SimpleGraph.mem_neighborFinset, psGraph_adj_of_nodup (hQ j hj)]
        exact hadj
    have h1 := card_le_card hsub
    have h2 := card_union_le (Cand x ∪ Nb) U
    have h3 := card_union_le (Cand x) Nb
    have h4 : 2 * #(A₀ ∪ B₀) + 2 * i + #U ≤ #((side x).filter (G.Adj x)) := by
      rw [← neighboursIn_eq_card_filter_adj]
      by_cases hxA : x ∈ A₀
      · simp only [side, hxA, ↓reduceIte]; exact hsA x hxA
      · have hxB : x ∈ B₀ := (mem_union.1 hx).resolve_left hxA
        simp only [side, hxA, ↓reduceIte]; exact hsB x hxB
    omega
  have hsideAB : ∀ x w, w ∈ side x → w ∈ A ∪ B := by
    intro x w hw
    by_cases hxA : x ∈ A₀
    · simp only [side, hxA, ↓reduceIte] at hw; exact mem_union_right _ hw
    · simp only [side, hxA, ↓reduceIte] at hw; exact mem_union_left _ hw
  obtain ⟨P', hP', hQ', hinf, -, hedge, hcard⟩ := exists_pendant_extension (R := G.Adj)
    (fun u v h => h.symm) hpart hM hMin Cand
    (fun x hx w hw => by
      have hw' := (mem_filter.1 hw).1
      simp only [side, hx, ↓reduceIte] at hw'; exact hw')
    (fun y hy w hw => by
      have : y ∉ A₀ := fun h =>
        not_mem_AA0_of_B' hpart (mem_union_right _ hy) (mem_union_right _ h)
      have hw' := (mem_filter.1 hw).1
      simp only [side, this, ↓reduceIte] at hw'; exact hw')
    (fun x _ w hw => (mem_filter.1 hw).2.1)
    (fun x _ w hw p hp hwp => by
      have hw' := mem_filter.1 hw
      exact hw'.2.2.2 (hU p hp w hwp (hsideAB x w hw'.1)))
    hsize
  refine ⟨P', hP', hQ', hinf, fun p' hp' u v huv => ?_, hcard⟩
  have hpend : ∀ x w, x ∈ A₀ ∪ B₀ → w ∈ Cand x → POK A A₀ B B₀ Q i x w := by
    intro x w hx hw
    have hw' := mem_filter.1 hw
    refine ⟨hx, ?_, hw'.2.2.1⟩
    have hw1 := hw'.1
    by_cases hxA : x ∈ A₀
    · simp only [side, hxA, ↓reduceIte] at hw1; exact Or.inl ⟨hxA, hw1⟩
    · simp only [side, hxA, ↓reduceIte] at hw1
      exact Or.inr ⟨(mem_union.1 hx).resolve_left hxA, hw1⟩
  rcases hedge p' hp' u v huv with h | ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (hpend u v hu hv))
  · exact Or.inr (Or.inr (hpend v u hv hu))

/-- The inductive construction of the systems `Q₀, …, Q_{R-1}`. -/
theorem exists_good_family (hpart : IsPart4 A A₀ B B₀) (Mi : ℕ → Finset (List V)) (R : ℕ)
    (hMi : ∀ i < R, IsPathSys G.Adj (Mi i) ∧ ∀ p ∈ Mi i, ∀ v ∈ p.tail.dropLast, v ∈ A₀ ∪ B₀)
    (U : ℕ → Finset V) (hU : ∀ i < R, ∀ p ∈ Mi i, ∀ w ∈ p, w ∈ A ∪ B → w ∈ U i)
    (hsA : ∀ i < R, ∀ x ∈ A₀, 2 * #(A₀ ∪ B₀) + 2 * i + #(U i) ≤ neighboursIn G B x)
    (hsB : ∀ i < R, ∀ y ∈ B₀, 2 * #(A₀ ∪ B₀) + 2 * i + #(U i) ≤ neighboursIn G A y) :
    ∃ Q : ℕ → Finset (List V), ∀ i < R, Good427 G A A₀ B B₀ (Mi i) Q i (Q i) := by
  suffices h : ∀ r ≤ R, ∃ Q : ℕ → Finset (List V), ∀ i < r,
      Good427 G A A₀ B B₀ (Mi i) Q i (Q i) from h R le_rfl
  intro r
  induction r with
  | zero => intro _; exact ⟨fun _ => ∅, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ r ih =>
    intro hr
    obtain ⟨Q, hQ⟩ := ih (by omega)
    obtain ⟨P, hP⟩ := exists_good_step hpart (hMi r (by omega)).1 (hMi r (by omega)).2 Q r
      (fun j hj => (hQ j hj).1) (U r) (hU r (by omega)) (hsA r (by omega)) (hsB r (by omega))
    refine ⟨fun j => if j = r then P else Q j, fun i hi => ?_⟩
    have hQ' : ∀ j < i, (fun j => if j = r then P else Q j) j = Q j := fun j hj => by
      simp only; rw [if_neg (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have e : (fun j => if j = r then P else Q j) i = Q i := by
        simp only; rw [if_neg (by omega)]
      rw [e]
      exact (hQ i hi).congr hQ'
    · have e : (fun j => if j = i then P else Q j) i = P := by simp
      rw [e]
      exact hP.congr hQ'

/-- Edges of a path system containing `M' ∪ M''` as in `Good427`. -/
theorem kind_of_good {M₁ M₂ : Finset (V × V)}
    (hM₁ : ∀ e ∈ M₁, ∀ e' ∈ M₁, e ≠ e' → e.1 ≠ e'.1 ∧ e.2 ≠ e'.2)
    {Q : ℕ → Finset (List V)} {i : ℕ} {P : Finset (List V)}
    (hG : Good427 G A A₀ B B₀ (compSys M₁ M₂) Q i P) {u v : V} (h : psAdj P u v) :
    MEdge M₁ M₂ u v ∨ POK A A₀ B B₀ Q i u v ∨ POK A A₀ B B₀ Q i v u := by
  have hmed : ∀ x y, psAdj (compSys M₁ M₂) x y → MEdge M₁ M₂ x y := by
    rintro x y ⟨q, hq, h | h⟩
    · rcases compSys_edge hM₁ hq h with h' | h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inl h'
      · exact Or.inr (Or.inr (Or.inl h'))
    · rcases compSys_edge hM₁ hq h with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr h'))
  obtain ⟨p', hp', h | h⟩ := h
  · rcases hG.2.2.2.1 p' hp' u v h with h1 | h1 | h1
    · exact Or.inl (hmed u v h1)
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  · rcases hG.2.2.2.1 p' hp' v u h with h1 | h1 | h1
    · exact Or.inl (hmed v u h1).symm
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h1)

/-- **Lemma 4.2.7.** -/
theorem lemma_4_2_7 (hW : IsWeakFramework F G ε ε' K D A A₀ B B₀) (hba : #B₀ ≤ #A₀)
    (hD : 14 * (#A₀ + #B₀) ≤ D) (hD' : 2 * ε' * Fintype.card V ≤ D) :
    ∃ Q : ℕ → Finset (List V),
      (∀ i < #A₀ + #B₀, IsPathSys G.Adj (Q i) ∧ IsA0B0Sys A A₀ B B₀ (Q i) ∧
        IsBalanced (psGraph (Q i)) 2 A A₀ B B₀ ∧ #(Q i) ≤ 3 * (#A₀ + #B₀)) ∧
      (∀ x ∈ A₀, ∀ y ∈ B₀, G.Adj x y → ∃ i < #A₀ + #B₀, psAdj (Q i) x y) ∧
      (∀ i < #A₀ + #B₀, ∀ j < #A₀ + #B₀, i ≠ j → ∀ u v, psAdj (Q i) u v →
        ¬ psAdj (Q j) u v) ∧
      (∀ i < #A₀ + #B₀, ∀ u v, psAdj (Q i) u v → u ∈ A → v ∉ B) := by
  have hP := hW.part
  obtain ⟨M₁, M₂, hC, hcov, hd1, hd2, hsw⟩ := exists_427_matchings hW hba (by omega) hD'
  set R := #A₀ + #B₀ with hR
  have hd01 : Disjoint A₀ B₀ := by
    rw [disjoint_left]; intro v h1 h2
    exact not_mem_AA0_of_B' hP (mem_union_right _ h2) (mem_union_right _ h1)
  have hW01 : #(A₀ ∪ B₀) = R := card_union_of_disjoint hd01
  have m1 : ∀ i < R, ∀ x y, (x, y) ∈ M₁ i → pidx A A₀ B x = 1 ∧ pidx A A₀ B y = 3 :=
    fun i hi x y h => ⟨pidx_A0 hP ((hC i hi).1.h1 _ h).1, pidx_B0 hP ((hC i hi).1.h1 _ h).2.1⟩
  have m2 : ∀ i < R, ∀ x y, (x, y) ∈ M₂ i → pidx A A₀ B x ≤ 1 ∧ pidx A A₀ B y ≤ 1 :=
    fun i hi x y h => ⟨pidx_X hP ((hC i hi).1.h2 _ h).1, pidx_X hP ((hC i hi).1.h2 _ h).2.1⟩
  -- the vertices of `M'ᵢ ∪ M''ᵢ` in `A ∪ B`
  have hU : ∀ i < R, ∀ p ∈ compSys (M₁ i) (M₂ i), ∀ w ∈ p, w ∈ A ∪ B →
      w ∈ bipPairVerts (M₂ i) := by
    intro i hi p hp w hw hwAB
    have hab := pidx_AB hP hwAB
    rcases mem_union.1 hp with hp | hp
    · obtain ⟨e, he, rfl⟩ := mem_image.1 hp
      rcases mem_compPath.1 hw with h | h | h | h
      · exact mem_bipPairVerts.2 ⟨e, he, Or.inl h⟩
      · exact mem_bipPairVerts.2 ⟨e, he, Or.inr h⟩
      · have := (m1 i hi _ _ h).2; omega
      · have := (m1 i hi _ _ h).2; omega
    · obtain ⟨e, he, rfl⟩ := mem_image.1 hp
      have := m1 i hi e.1 e.2 (mem_filter.1 he).1
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> omega
  have hUc : ∀ i < R, #(bipPairVerts (M₂ i)) ≤ 2 * (#A₀ - #B₀) := fun i hi =>
    (card_pairVerts_le _).trans (by rw [(hC i hi).2])
  -- degrees into the other side
  have hsA : ∀ i < R, ∀ x ∈ A₀, 2 * #(A₀ ∪ B₀) + 2 * i + #(bipPairVerts (M₂ i)) ≤
      neighboursIn G B x := by
    intro i hi x hx
    have h1 := degree_eq_add G (A ∪ A₀) x
    rw [hP.compl_eq, hW.bal.b2 x (mem_union_left _ hx)] at h1
    have h2 := hW.halfA x (mem_union_right _ hx)
    rw [hW.bal.b2 x (mem_union_left _ hx)] at h2
    have h3 := neighboursIn_union_le_card G B B₀ x
    have h4 := hUc i hi
    omega
  have hsB : ∀ i < R, ∀ y ∈ B₀, 2 * #(A₀ ∪ B₀) + 2 * i + #(bipPairVerts (M₂ i)) ≤
      neighboursIn G A y := by
    intro i hi y hy
    have hc : (B ∪ B₀)ᶜ = A ∪ A₀ := by rw [← hP.compl_eq, compl_compl]
    have h1 := degree_eq_add G (B ∪ B₀) y
    rw [hc, hW.bal.b2 y (mem_union_right _ hy)] at h1
    have h2 := hW.halfB y (mem_union_right _ hy)
    rw [hW.bal.b2 y (mem_union_right _ hy)] at h2
    have h3 := neighboursIn_union_le_card G A A₀ y
    have h4 := hUc i hi
    omega
  obtain ⟨Q, hQ⟩ := exists_good_family hP (fun i => compSys (M₁ i) (M₂ i)) R
    (fun i hi => compSys_spec (hC i hi).1) (fun i => bipPairVerts (M₂ i)) hU hsA hsB
  have kind := fun i (hi : i < R) {u v : V} (h : psAdj (Q i) u v) =>
    kind_of_good (hC i hi).1.h1m (hQ i hi) h
  have pend_not : ∀ j < R, ∀ x w, IsPend A A₀ B B₀ x w → MEdge (M₁ j) (M₂ j) x w → False := by
    intro j hj x w hp hm
    have hp' : (pidx A A₀ B x = 1 ∧ pidx A A₀ B w = 2) ∨
        (pidx A A₀ B x = 3 ∧ pidx A A₀ B w = 0) := by
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨pidx_A0 hP h1, pidx_B hP h2⟩
      · exact Or.inr ⟨pidx_B0 hP h1, pidx_A hP h2⟩
    rcases hm with h | h | h | h
    · have := m1 j hj _ _ h; omega
    · have := m1 j hj _ _ h; omega
    · have := m2 j hj _ _ h; omega
    · have := m2 j hj _ _ h; omega
  have medge_disj : ∀ i < R, ∀ j < R, i ≠ j → ∀ u v, MEdge (M₁ i) (M₂ i) u v →
      MEdge (M₁ j) (M₂ j) u v → False := by
    intro i hi j hj hij u v h1 h2
    rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2
    all_goals first
      | exact hij (hd1 _ _ _ h1 h2)
      | exact hij (hd2 _ hi _ hj _ h1 h2)
      | exact hsw _ _ _ h1 h2
      | (have := m1 i hi _ _ h1; have := m1 j hj _ _ h2; omega)
      | (have := m1 i hi _ _ h1; have := m2 j hj _ _ h2; omega)
      | (have := m2 i hi _ _ h1; have := m1 j hj _ _ h2; omega)
  have hlt : ∀ i < R, ∀ j < R, i < j → ∀ u v, psAdj (Q i) u v → psAdj (Q j) u v → False := by
    intro i hi j hj hij u v hu hv
    rcases kind j hj hv with mj | pj | pj
    · rcases kind i hi hu with mi | pi | pi
      · exact medge_disj i hi j hj (by omega) u v mi mj
      · exact pend_not j hj u v pi.2.1 mj
      · exact pend_not j hj v u pi.2.1 mj.symm
    · exact pj.2.2 i hij hu
    · exact pj.2.2 i hij hu.symm
  refine ⟨Q, fun i hi => ⟨(hQ i hi).1, (hQ i hi).2.1, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- balance
    refine isBalanced_psGraph_of_inside hP (hQ i hi).1 (hQ i hi).2.1 hW.card_eq (M₂ i)
      (fun e he => ⟨((hC i hi).1.h2 e he).1, ((hC i hi).1.h2 e he).2.1, ?_⟩)
      (fun e he => hsw i i e he) (fun u v hu hv h => ?_) (fun u v hu hv h => ?_) ?_
    · obtain ⟨q, hq, hinf⟩ := compSys_M₂ (M₁ := M₁ i) he
      obtain ⟨p', hp', hqp⟩ := (hQ i hi).2.2.1 q hq
      exact ⟨p', hp', Or.inl (hinf.trans hqp)⟩
    · have hu' := pidx_X hP hu
      have hv' := pidx_X hP hv
      rcases kind i hi h with (h1 | h1 | h1 | h1) | h1 | h1
      · have := m1 i hi _ _ h1; omega
      · have := m1 i hi _ _ h1; omega
      · exact Or.inl h1
      · exact Or.inr h1
      · rcases h1.2.1 with ⟨-, h2⟩ | ⟨h2, -⟩
        · have := pidx_B hP h2; omega
        · have := pidx_B0 hP h2; omega
      · rcases h1.2.1 with ⟨-, h2⟩ | ⟨h2, -⟩
        · have := pidx_B hP h2; omega
        · have := pidx_B0 hP h2; omega
    · have hu' := pidx_Y hP hu
      have hv' := pidx_Y hP hv
      rcases kind i hi h with (h1 | h1 | h1 | h1) | h1 | h1
      · have := m1 i hi _ _ h1; omega
      · have := m1 i hi _ _ h1; omega
      · have := m2 i hi _ _ h1; omega
      · have := m2 i hi _ _ h1; omega
      · rcases h1.2.1 with ⟨h2, -⟩ | ⟨-, h2⟩
        · have := pidx_A0 hP h2; omega
        · have := pidx_A hP h2; omega
      · rcases h1.2.1 with ⟨h2, -⟩ | ⟨-, h2⟩
        · have := pidx_A0 hP h2; omega
        · have := pidx_A hP h2; omega
    · rw [(hC i hi).2]; omega
  · -- number of paths
    have h1 := (hQ i hi).2.2.2.2
    have h2 : #(compSys (M₁ i) (M₂ i)) ≤ #(M₂ i) + #(M₁ i) := by
      unfold compSys
      refine (card_union_le _ _).trans (add_le_add card_image_le ?_)
      exact card_image_le.trans (card_filter_le _ _)
    have h3 : #(M₁ i) ≤ #A₀ := by
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro e he
        exact mem_coe.2 ((hC i hi).1.h1 e (mem_coe.1 he)).1
      · intro e he e' he' h
        by_contra hne
        exact ((hC i hi).1.h1m e (mem_coe.1 he) e' (mem_coe.1 he') hne).1 h
    rw [(hC i hi).2] at h2
    rw [hW01] at h1
    omega
  · -- cover
    intro x hx y hy hxy
    obtain ⟨i, hi, hm⟩ := hcov x hx y hy hxy
    obtain ⟨q, hq, hinf⟩ := compSys_M₁ (M₂ := M₂ i) (hC i hi).1.h1m hm
    obtain ⟨p', hp', hqp⟩ := (hQ i hi).2.2.1 q hq
    refine ⟨i, hi, p', hp', ?_⟩
    rcases hinf with h | h
    · exact Or.inl (h.trans hqp)
    · exact Or.inr (h.trans hqp)
  · -- edge-disjointness
    intro i hi j hj hij u v hu hv
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hlt i hi j hj h u v hu hv
    · exact hlt j hj i hi h u v hv hu
  · -- no `AB`-edges
    intro i hi u v h hu hv
    have hu' := pidx_A hP hu
    have hv' := pidx_B hP hv
    rcases kind i hi h with (h1 | h1 | h1 | h1) | h1 | h1
    · have := m1 i hi _ _ h1; omega
    · have := m1 i hi _ _ h1; omega
    · have := m2 i hi _ _ h1; omega
    · have := m2 i hi _ _ h1; omega
    · have := pidx_W hP h1.1; omega
    · have := pidx_W hP h1.1; omega

end Lemma427

end CKLOT
