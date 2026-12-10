/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipBlockHam
public import CKLOTBipartite.BipPathSys

/-!
# Lemma 4.2.8: extending a balanced `A₀B₀`-path system to a Hamilton cycle

Memoir Lemma 4.2.8 is Corollary 5.4 of KLOS [20], cited without proof. Here it is derived from
`exists_block_hamilton`: the units are the paths of `P` (an `AA`-path is an `A`-unit, a `BB`-path a
`B`-unit, `AB`- and `BA`-paths, the latter reversed, are `AB`-units) and the uncovered vertices of
`A` and `B` as single units. Balancedness (as many endpoints in `A` as in `B`) gives as many
`A`-units as `B`-units.

`exists_ham_extension`: if `|A| = |B|`, `P` is an `A₀B₀`-path system with at most `α|A|/4`
paths and as many endpoints in `A` as in `B`, and every vertex of `A` (resp. `B`) has at least
`(1/2 + α)|A|` `H`-neighbours in `B` (resp. `A`), then there is a Hamilton cycle containing every
path of `P` as a segment whose other consecutive pairs are `H`-edges.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

universe u

set_option maxHeartbeats 1000000 in
/-- **Lemma 4.2.8** (Hamilton cycles through balanced `A₀B₀`-path systems). Balance is stated
as `|A ∩ V(P)| = |B ∩ V(P)|`; by `card_filter_mem_paths` this is the memoir's "as many endpoints
in `A` as in `B`" (Proposition 4.2.5). -/
theorem exists_ham_extension (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1 / 2) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      (A A₀ B B₀ : Finset V) (P : Finset (List V)) (R : V → V → Prop),
      IsPart4 A A₀ B B₀ → N₀ ≤ #A → #A = #B → IsPathSys R P → IsA0B0Sys A A₀ B B₀ P →
      (∀ u v, R u v → R v u) →
      #(A.filter fun v => ∃ p ∈ P, v ∈ p) = #(B.filter fun v => ∃ p ∈ P, v ∈ p) →
      (#P : ℝ) ≤ α / 4 * #A →
      (∀ v ∈ A, ∃ S ⊆ B, (1 / 2 + α) * #A ≤ #S ∧ ∀ w ∈ S, H.Adj v w) →
      (∀ v ∈ B, ∃ S ⊆ A, (1 / 2 + α) * #A ≤ #S ∧ ∀ w ∈ S, H.Adj v w) →
      ∃ T : List V, T.Nodup ∧ (∀ v, v ∈ T) ∧ CycChain (fun u v => R u v ∨ H.Adj u v) T ∧
        ∀ p ∈ P, p <:+: T ∨ p.reverse <:+: T := by
  obtain ⟨N₁, hN₁⟩ := exists_block_hamilton.{u} (α / 2) (by positivity) (by linarith)
  refine ⟨N₁ + 1, ?_⟩
  intro V _ _ H A A₀ B B₀ P R hpart hN hAB hP hQ hRs hbal hPsize hdA hdB
  have hdisjAB : Disjoint A B := by
    have := hpart.disjoint_AB
    exact disjoint_of_subset_left subset_union_left (disjoint_of_subset_right subset_union_left this)
  have hAV0 : ∀ v ∈ A, v ∉ A₀ ∪ B₀ := by
    intro v hv h
    rcases mem_union.1 h with h | h
    · exact disjoint_left.1 hpart.1 hv h
    · exact disjoint_left.1 hpart.disjoint_AB (mem_union_left _ hv) (mem_union_right _ h)
  have hBV0 : ∀ v ∈ B, v ∉ A₀ ∪ B₀ := by
    intro v hv h
    rcases mem_union.1 h with h | h
    · exact disjoint_left.1 hpart.disjoint_AB (mem_union_right _ h) (mem_union_left _ hv)
    · exact disjoint_left.1 hpart.2.1 hv h
  -- reverse the `BA`-paths
  let c : List V → Prop := fun p => (∃ a ∈ p.head?, a ∈ B) ∧ ∃ a ∈ p.getLast?, a ∈ A
  set P' := P.image fun p => if c p then p.reverse else p with hP'def
  have hP' : IsPathSys R P' := hP.orient hRs c
  have hQ' : IsA0B0Sys A A₀ B B₀ P' := hQ.orient c
  have hcov : ∀ v, (∃ p ∈ P', v ∈ p) ↔ ∃ p ∈ P, v ∈ p := fun v => mem_orient_iff
  have hP'size : (#P' : ℝ) ≤ α / 4 * #A := (Nat.cast_le.2 card_image_le).trans hPsize
  -- endpoint predicates
  let hA : List V → Prop := fun p => ∃ a ∈ p.head?, a ∈ A
  let hB : List V → Prop := fun p => ∃ a ∈ p.head?, a ∈ B
  let lA : List V → Prop := fun p => ∃ a ∈ p.getLast?, a ∈ A
  let lB : List V → Prop := fun p => ∃ a ∈ p.getLast?, a ∈ B
  have hends : ∀ p ∈ P', (hA p ∨ hB p) ∧ (lA p ∨ lB p) ∧ ¬ (hA p ∧ hB p) ∧ ¬ (lA p ∧ lB p) := by
    intro p hp
    obtain ⟨a, b, ha, hb⟩ := exists_head_last (hP'.len p hp)
    have h1 := hQ'.head_mem p hp a ha
    have h2 := hQ'.last_mem p hp b hb
    simp only [hA, hB, lA, lB, ha, hb, Option.mem_def, Option.some.injEq, exists_eq_left']
    refine ⟨mem_union.1 h1, mem_union.1 h2, fun h => disjoint_left.1 hdisjAB h.1 h.2,
      fun h => disjoint_left.1 hdisjAB h.1 h.2⟩
  have noBA : ∀ p ∈ P', ¬ (hB p ∧ lA p) := by
    intro p' hp' h
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hp'
    by_cases hc : c p
    · simp only [hc, if_true] at h
      obtain ⟨⟨a, ha, haB⟩, -⟩ := h
      obtain ⟨-, ⟨b, hb, hbA⟩⟩ := hc
      rw [List.head?_reverse] at ha
      exact disjoint_left.1 hdisjAB (Option.some_inj.1 (hb.symm.trans ha) ▸ hbA) haB
    · simp only [hc, if_false] at h
      exact hc h
  -- the three classes of paths
  set AA := P'.filter fun p => hA p ∧ lA p
  set BB := P'.filter fun p => hB p ∧ lB p
  set AB := P'.filter fun p => hA p ∧ lB p
  have hinA : ∀ p ∈ P', ∀ v ∈ p.tail.dropLast, v ∉ A :=
    fun p hp v hv hvA => hAV0 v hvA (hQ'.inner p hp v hv)
  have hinB : ∀ p ∈ P', ∀ v ∈ p.tail.dropLast, v ∉ B :=
    fun p hp v hv hvB => hBV0 v hvB (hQ'.inner p hp v hv)
  have cA : #(A.filter fun v => ∃ p ∈ P', v ∈ p) = #(P'.filter hA) + #(P'.filter lA) := by
    convert card_filter_mem_paths hP' hinA
  have cB : #(B.filter fun v => ∃ p ∈ P', v ∈ p) = #(P'.filter hB) + #(P'.filter lB) := by
    convert card_filter_mem_paths hP' hinB
  have chA : #(P'.filter hA) = #AA + #AB := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext p
      simp only [AA, AB, mem_filter, mem_union]
      constructor
      · rintro ⟨hp, h⟩
        rcases (hends p hp).2.1 with hl | hl
        · exact Or.inl ⟨hp, h, hl⟩
        · exact Or.inr ⟨hp, h, hl⟩
      · rintro (⟨hp, h, -⟩ | ⟨hp, h, -⟩) <;> exact ⟨hp, h⟩
    · rw [disjoint_left]
      intro p h1 h2
      simp only [AA, AB, mem_filter] at h1 h2
      exact (hends p h1.1).2.2.2 ⟨h1.2.2, h2.2.2⟩
  have clA : #(P'.filter lA) = #AA := by
    congr 1
    ext p
    simp only [AA, mem_filter]
    constructor
    · rintro ⟨hp, hl⟩
      rcases (hends p hp).1 with h | h
      · exact ⟨hp, h, hl⟩
      · exact absurd ⟨h, hl⟩ (noBA p hp)
    · rintro ⟨hp, -, hl⟩; exact ⟨hp, hl⟩
  have chB : #(P'.filter hB) = #BB := by
    congr 1
    ext p
    simp only [BB, mem_filter]
    constructor
    · rintro ⟨hp, h⟩
      rcases (hends p hp).2.1 with hl | hl
      · exact absurd ⟨h, hl⟩ (noBA p hp)
      · exact ⟨hp, h, hl⟩
    · rintro ⟨hp, h, -⟩; exact ⟨hp, h⟩
  have clB : #(P'.filter lB) = #BB + #AB := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext p
      simp only [BB, AB, mem_filter, mem_union]
      constructor
      · rintro ⟨hp, hl⟩
        rcases (hends p hp).1 with h | h
        · exact Or.inr ⟨hp, h, hl⟩
        · exact Or.inl ⟨hp, h, hl⟩
      · rintro (⟨hp, -, hl⟩ | ⟨hp, -, hl⟩) <;> exact ⟨hp, hl⟩
    · rw [disjoint_left]
      intro p h1 h2
      simp only [BB, AB, mem_filter] at h1 h2
      exact (hends p h1.1).2.2.1 ⟨h2.2.1, h1.2.1⟩
  set cov : V → Prop := fun v => ∃ p ∈ P', v ∈ p
  have hbal' : #(A.filter cov) = #(B.filter cov) := by
    have e1 : A.filter cov = A.filter fun v => ∃ p ∈ P, v ∈ p := filter_congr fun v _ => hcov v
    have e2 : B.filter cov = B.filter fun v => ∃ p ∈ P, v ∈ p := filter_congr fun v _ => hcov v
    rw [e1, e2]; exact hbal
  have hAABB : #AA = #BB := by
    have h1 : #(A.filter cov) = 2 * #AA + #AB := by rw [cA, chA, clA]; ring
    have h2 : #(B.filter cov) = 2 * #BB + #AB := by rw [cB, chB, clB]; ring
    omega
  -- the single units
  set UA := (A.filter fun v => ¬ cov v).image fun v => [v]
  set UB := (B.filter fun v => ¬ cov v).image fun v => [v]
  have cUA : #UA = #(A.filter fun v => ¬ cov v) := card_image_of_injective _ List.singleton_injective
  have cUB : #UB = #(B.filter fun v => ¬ cov v) := card_image_of_injective _ List.singleton_injective
  have hsplitA := card_filter_add_card_filter_not (s := A) cov
  have hsplitB := card_filter_add_card_filter_not (s := B) cov
  have hlenP : ∀ p ∈ P', ∀ v, p ≠ [v] := by
    intro p hp v h; have := hP'.len p hp; rw [h] at this; simp at this
  have dAAU : Disjoint AA UA := by
    rw [disjoint_left]; intro p hp hpU
    obtain ⟨v, -, rfl⟩ := mem_image.1 hpU
    exact hlenP _ (mem_filter.1 hp).1 v rfl
  have dBBU : Disjoint BB UB := by
    rw [disjoint_left]; intro p hp hpU
    obtain ⟨v, -, rfl⟩ := mem_image.1 hpU
    exact hlenP _ (mem_filter.1 hp).1 v rfl
  set X := AA ∪ UA
  set Y := BB ∪ UB
  set Z := AB
  have hXY : #X = #Y := by
    rw [card_union_of_disjoint dAAU, card_union_of_disjoint dBBU, cUA, cUB]
    have h1 : #(A.filter cov) = 2 * #AA + #AB := by rw [cA, chA, clA]; ring
    have h2 : #(B.filter cov) = 2 * #BB + #AB := by rw [cB, chB, clB]; ring
    omega
  have hXZ : #X + #Z ≤ #A := by
    rw [card_union_of_disjoint dAAU, cUA]
    have h1 : #(A.filter cov) = 2 * #AA + #AB := by rw [cA, chA, clA]; ring
    have hZ : #Z = #AB := rfl
    omega
  have exall : ∀ (o : Option V) (S : Finset V), (∃ a ∈ o, a ∈ S) → ∀ a ∈ o, a ∈ S := by
    rintro o S ⟨a, ha, haS⟩ b hb
    rw [Option.mem_def] at ha hb
    rw [ha] at hb
    exact Option.some_inj.1 hb ▸ haS
  have hW : ∀ L ∈ X ∪ Y ∪ Z, L ∈ P' ∨ ∃ v, ¬ cov v ∧ L = [v] := by
    intro L hL
    simp only [X, Y, Z, mem_union] at hL
    rcases hL with ((h | h) | (h | h)) | h
    · exact Or.inl (mem_filter.1 h).1
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 h; exact Or.inr ⟨v, (mem_filter.1 hv).2, rfl⟩
    · exact Or.inl (mem_filter.1 h).1
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 h; exact Or.inr ⟨v, (mem_filter.1 hv).2, rfl⟩
    · exact Or.inl (mem_filter.1 h).1
  have hP'W : ∀ p ∈ P', p ∈ X ∪ Y ∪ Z := by
    intro p hp
    rcases (hends p hp).1 with h | h <;> rcases (hends p hp).2.1 with l | l
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hp, h, l⟩)))
    · exact mem_union_right _ (mem_filter.2 ⟨hp, h, l⟩)
    · exact absurd ⟨h, l⟩ (noBA p hp)
    · exact mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hp, h, l⟩)))
  have hAcov : (#(A.filter cov) : ℝ) ≤ α / 2 * #A := by
    have : #(A.filter cov) ≤ 2 * #P' := by
      rw [cA]; have := card_filter_le P' hA; have := card_filter_le P' lA; omega
    have : (#(A.filter cov) : ℝ) ≤ 2 * #P' := by exact_mod_cast this
    linarith
  have hBcov : (#(B.filter cov) : ℝ) ≤ α / 2 * #A := by
    have : #(B.filter cov) ≤ 2 * #P' := by
      rw [cB]; have := card_filter_le P' hB; have := card_filter_le P' lB; omega
    have : (#(B.filter cov) : ℝ) ≤ 2 * #P' := by exact_mod_cast this
    linarith
  have hdA' : ∀ v ∈ A, ∃ S ⊆ B, (1 / 2 + α / 2) * #A ≤ #S ∧ ∀ w ∈ S, [w] ∈ Y ∧ H.Adj v w := by
    intro v hv
    obtain ⟨S, hSB, hS, hSw⟩ := hdA v hv
    refine ⟨S.filter fun w => ¬ cov w, (filter_subset _ _).trans hSB, ?_, ?_⟩
    · have h1 := card_filter_add_card_filter_not (s := S) cov
      have h2 : #(S.filter cov) ≤ #(B.filter cov) := card_le_card (filter_subset_filter _ hSB)
      have : (#S : ℝ) = #(S.filter cov) + #(S.filter fun w => ¬ cov w) := by exact_mod_cast h1.symm
      have : (#(S.filter cov) : ℝ) ≤ #(B.filter cov) := by exact_mod_cast h2
      linarith
    · intro w hw
      obtain ⟨hwS, hwc⟩ := mem_filter.1 hw
      exact ⟨mem_union_right _ (mem_image.2 ⟨w, mem_filter.2 ⟨hSB hwS, hwc⟩, rfl⟩), hSw w hwS⟩
  have hdB' : ∀ v ∈ B, ∃ S ⊆ A, (1 / 2 + α / 2) * #A ≤ #S ∧ ∀ w ∈ S, [w] ∈ X ∧ H.Adj v w := by
    intro v hv
    obtain ⟨S, hSA, hS, hSw⟩ := hdB v hv
    refine ⟨S.filter fun w => ¬ cov w, (filter_subset _ _).trans hSA, ?_, ?_⟩
    · have h1 := card_filter_add_card_filter_not (s := S) cov
      have h2 : #(S.filter cov) ≤ #(A.filter cov) := card_le_card (filter_subset_filter _ hSA)
      have : (#S : ℝ) = #(S.filter cov) + #(S.filter fun w => ¬ cov w) := by exact_mod_cast h1.symm
      have : (#(S.filter cov) : ℝ) ≤ #(A.filter cov) := by exact_mod_cast h2
      linarith
    · intro w hw
      obtain ⟨hwS, hwc⟩ := mem_filter.1 hw
      exact ⟨mem_union_right _ (mem_image.2 ⟨w, mem_filter.2 ⟨hSA hwS, hwc⟩, rfl⟩), hSw w hwS⟩
  have hBne : B.Nonempty := card_pos.1 (by omega)
  obtain ⟨T, hTnd, hTall, hTch, hTinf⟩ := hN₁ H R A B X Y Z #A (by omega) hdisjAB hBne
    (by
      intro L hL
      rcases hW L hL with hp | ⟨v, -, rfl⟩
      · intro h; have := hP'.len L hp; rw [h] at this; simp at this
      · simp)
    (by
      intro L hL
      rcases hW L hL with hp | ⟨v, -, rfl⟩
      · exact hP'.nodup L hp
      · simp)
    (by
      intro L hL L' hL' hne v hv hv'
      rcases hW L hL with hp | ⟨w, hw, rfl⟩ <;> rcases hW L' hL' with hq | ⟨w', hw', rfl⟩
      · exact hP'.disj L hp L' hq hne v hv hv'
      · rw [List.mem_singleton] at hv'; subst hv'; exact hw' ⟨L, hp, hv⟩
      · rw [List.mem_singleton] at hv; subst hv; exact hw ⟨L', hq, hv'⟩
      · rw [List.mem_singleton] at hv hv'; subst hv; subst hv'; exact hne rfl)
    (by
      intro v
      by_cases hv : cov v
      · obtain ⟨p, hp, hvp⟩ := hv
        exact ⟨p, hP'W p hp, hvp⟩
      · have hvV0 : v ∉ A₀ ∪ B₀ := fun h => hv (hQ'.cover v h)
        have hvAB : v ∈ A ∨ v ∈ B := by
          by_cases hvA' : v ∈ A ∪ A₀
          · rcases mem_union.1 hvA' with h | h
            · exact Or.inl h
            · exact absurd (mem_union_left _ h) hvV0
          · have : v ∈ B ∪ B₀ := hpart.compl_eq ▸ mem_compl.2 hvA'
            rcases mem_union.1 this with h | h
            · exact Or.inr h
            · exact absurd (mem_union_right _ h) hvV0
        refine ⟨[v], ?_, List.mem_singleton_self v⟩
        simp only [X, Y, Z, UA, UB, mem_union, mem_image, mem_filter]
        rcases hvAB with h | h
        · exact Or.inl (Or.inl (Or.inr ⟨v, ⟨h, hv⟩, rfl⟩))
        · exact Or.inl (Or.inr (Or.inr ⟨v, ⟨h, hv⟩, rfl⟩)))
    (by
      intro L hL
      rcases hW L hL with hp | ⟨v, -, rfl⟩
      · exact hP'.chain L hp
      · exact List.isChain_singleton v)
    (by
      intro L hL
      rcases mem_union.1 hL with h | h
      · have h' := (mem_filter.1 h).2
        exact ⟨exall _ _ h'.1, exall _ _ h'.2⟩
      · obtain ⟨v, hv, rfl⟩ := mem_image.1 h
        have := (mem_filter.1 hv).1
        simp [this])
    (by
      intro L hL
      rcases mem_union.1 hL with h | h
      · have h' := (mem_filter.1 h).2
        exact ⟨exall _ _ h'.1, exall _ _ h'.2⟩
      · obtain ⟨v, hv, rfl⟩ := mem_image.1 h
        have := (mem_filter.1 hv).1
        simp [this])
    (by
      intro L hL
      have h' := (mem_filter.1 hL).2
      exact ⟨exall _ _ h'.1, exall _ _ h'.2⟩)
    hXY hXZ hdA' hdB'
  refine ⟨T, hTnd, hTall, hTch, fun p hp => ?_⟩
  have hp' : (if c p then p.reverse else p) ∈ P' := mem_image_of_mem _ hp
  have := hTinf _ (hP'W _ hp')
  split_ifs at this
  · exact Or.inr this
  · exact Or.inl this

end CKLOT
