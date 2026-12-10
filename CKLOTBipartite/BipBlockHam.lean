/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipDirRobust
public import CKLOTTwoCliques.TwoCliques.CyclicList
public import OverfullWork.DenseHall

/-!
# Hamilton cycles through prescribed blocks in dense bipartite graphs

This is the engine behind Lemma 4.2.8 (KLOS [20], Corollary 5.4, cited without proof in the
memoir). The vertex set is covered by pairwise disjoint lists ("units"):

* `X`: units starting and ending in `A` (single vertices of `A`, `AA`-paths);
* `Y`: units starting and ending in `B` (single vertices of `B`, `BB`-paths);
* `Z`: units starting in `A` and ending in `B` (`AB`-paths),

each a chain for a relation `E` (the path edges), with `|X| = |Y|`. If every vertex of `A` is
`H`-adjacent to at least `(1/2 + α) N` single units of `Y` and vice versa (`|X| + |Z| ≤ N`), then
there is a Hamilton cycle `T` containing every unit as a segment whose other consecutive pairs are
`H`-edges (`exists_block_hamilton`).

Proof: a perfect matching `σ : X ≃ Y` with `H (last x) (head σx)` (Hall, 000032
`DenseHall.exists_matching_on`) glues the units into blocks `x ++ σx` (and `z ∈ Z`), all starting
in `A` and ending in `B`. On the blocks, `i → j` iff `H (last i) (head j)` is a digraph of minimum
semidegree `≥ (1/2 + α/2)·#blocks`, hence Hamiltonian (`exists_hamilton_of_minSemidegree`); the
flattened block cycle is the required cycle.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

universe u

theorem List.exists_head?_of_ne_nil {α : Type*} {L : List α} (h : L ≠ []) :
    ∃ a, L.head? = some a := by
  cases L with
  | nil => exact absurd rfl h
  | cons a _ => exact ⟨a, rfl⟩

theorem List.exists_getLast?_of_ne_nil {α : Type*} {L : List α} (h : L ≠ []) :
    ∃ a, L.getLast? = some a := ⟨L.getLast h, List.getLast?_eq_getLast h⟩

/-- **Hamilton cycles through prescribed blocks** (see the module docstring). -/
theorem exists_block_hamilton (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1 / 2) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (E : V → V → Prop)
      (A B : Finset V) (X Y Z : Finset (List V)) (N : ℕ),
      N₀ ≤ N → Disjoint A B → B.Nonempty →
      (∀ L ∈ X ∪ Y ∪ Z, L ≠ []) → (∀ L ∈ X ∪ Y ∪ Z, L.Nodup) →
      (∀ L ∈ X ∪ Y ∪ Z, ∀ L' ∈ X ∪ Y ∪ Z, L ≠ L' → ∀ v ∈ L, v ∉ L') →
      (∀ v, ∃ L ∈ X ∪ Y ∪ Z, v ∈ L) →
      (∀ L ∈ X ∪ Y ∪ Z, L.IsChain E) →
      (∀ L ∈ X, (∀ a ∈ L.head?, a ∈ A) ∧ ∀ a ∈ L.getLast?, a ∈ A) →
      (∀ L ∈ Y, (∀ a ∈ L.head?, a ∈ B) ∧ ∀ a ∈ L.getLast?, a ∈ B) →
      (∀ L ∈ Z, (∀ a ∈ L.head?, a ∈ A) ∧ ∀ a ∈ L.getLast?, a ∈ B) →
      #X = #Y → #X + #Z ≤ N →
      (∀ v ∈ A, ∃ S ⊆ B, (1 / 2 + α) * N ≤ #S ∧ ∀ w ∈ S, [w] ∈ Y ∧ H.Adj v w) →
      (∀ v ∈ B, ∃ S ⊆ A, (1 / 2 + α) * N ≤ #S ∧ ∀ w ∈ S, [w] ∈ X ∧ H.Adj v w) →
      ∃ T : List V, T.Nodup ∧ (∀ v, v ∈ T) ∧ CycChain (fun u v => E u v ∨ H.Adj u v) T ∧
        ∀ L ∈ X ∪ Y ∪ Z, L <:+: T := by
  obtain ⟨N₁, hN₁⟩ := exists_hamilton_of_minSemidegree.{u} (α / 2) (by positivity) (by linarith)
  refine ⟨2 * N₁ + ⌈4 / α⌉₊, ?_⟩
  intro V _ _ H E A B X Y Z N hN hAB hBne hne hnd hdisj hcov hch hXs hYs hZs hXY hm hdA hdB
  have hNα : 4 ≤ α * N := by
    have h1 : (⌈4 / α⌉₊ : ℝ) ≤ N := by exact_mod_cast (Nat.le_add_left _ _).trans hN
    have h2 : 4 / α ≤ ⌈4 / α⌉₊ := Nat.le_ceil _
    have := (div_le_iff₀ hα).1 (h2.trans h1)
    linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have memW : ∀ {L}, L ∈ X ∨ L ∈ Y ∨ L ∈ Z → L ∈ X ∪ Y ∪ Z := by
    intro L h; simp only [mem_union]; tauto
  -- `X`, `Y`, `Z` are pairwise disjoint families
  have hXnY : ∀ L ∈ X, L ∉ Y := by
    intro L hL hL'
    obtain ⟨a, ha⟩ := List.exists_head?_of_ne_nil (hne L (memW (Or.inl hL)))
    exact disjoint_left.1 hAB ((hXs L hL).1 a ha) ((hYs L hL').1 a ha)
  have hXnZ : ∀ L ∈ X, L ∉ Z := by
    intro L hL hL'
    obtain ⟨a, ha⟩ := List.exists_getLast?_of_ne_nil (hne L (memW (Or.inl hL)))
    exact disjoint_left.1 hAB ((hXs L hL).2 a ha) ((hZs L hL').2 a ha)
  have hYnZ : ∀ L ∈ Y, L ∉ Z := by
    intro L hL hL'
    obtain ⟨a, ha⟩ := List.exists_head?_of_ne_nil (hne L (memW (Or.inr (Or.inl hL))))
    exact disjoint_left.1 hAB ((hZs L hL').1 a ha) ((hYs L hL).1 a ha)
  -- Hall: `σ : X ≃ Y` with `H (last x) (head σx)`
  let r : List V → List V → Prop := fun x y => ∃ a ∈ x.getLast?, ∃ b ∈ y.head?, H.Adj a b
  set d := #Y - #Y / 2 with hd
  have hYN : #Y ≤ N := by omega
  have hdle : (d : ℝ) ≤ (1 / 2 + α) * N := by
    have h1 : 2 * d ≤ #Y + 1 := by omega
    have h2 : (2 * d : ℝ) ≤ #Y + 1 := by exact_mod_cast h1
    have h3 : (#Y : ℝ) ≤ N := by exact_mod_cast hYN
    nlinarith
  obtain ⟨σ, hσ⟩ := OverfullWork.DenseHall.exists_matching_on X Y r d hXY (by omega)
    (fun x hx => by
      obtain ⟨a, ha⟩ := List.exists_getLast?_of_ne_nil (hne x (memW (Or.inl hx)))
      obtain ⟨S, hSB, hS, hSw⟩ := hdA a ((hXs x hx).2 a ha)
      have hdS : d ≤ #S := by exact_mod_cast hdle.trans hS
      refine hdS.trans ?_
      rw [← card_image_of_injective S List.singleton_injective]
      refine card_le_card fun L hL => ?_
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hL
      exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).2
        ⟨(hSw w hw).1, a, ha, w, rfl, (hSw w hw).2⟩)
    (fun y hy => by
      obtain ⟨b, hb⟩ := List.exists_head?_of_ne_nil (hne y (memW (Or.inr (Or.inl hy))))
      obtain ⟨S, hSA, hS, hSw⟩ := hdB b ((hYs y hy).1 b hb)
      have hdS : d ≤ #S := by exact_mod_cast hdle.trans hS
      refine hdS.trans ?_
      rw [← card_image_of_injective S List.singleton_injective]
      refine card_le_card fun L hL => ?_
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hL
      exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).2
        ⟨(hSw w hw).1, w, rfl, b, hb, (hSw w hw).2.symm⟩)
  -- blocks
  let I := {x // x ∈ X} ⊕ {z // z ∈ Z}
  let blk : I → List V := fun i => match i with
    | Sum.inl x => x.1 ++ (σ x).1
    | Sum.inr z => z.1
  have hσY : ∀ x : {x // x ∈ X}, (σ x).1 ∈ Y := fun x => (σ x).2
  have blk_ne : ∀ i, blk i ≠ [] := by
    rintro (x | z)
    · simp only [blk, ne_eq, List.append_eq_nil_iff, not_and]
      exact fun h => absurd h (hne x.1 (memW (Or.inl x.2)))
    · exact hne z.1 (memW (Or.inr (Or.inr z.2)))
  have blk_head : ∀ i, ∃ a ∈ A, (blk i).head? = some a := by
    rintro (x | z)
    · obtain ⟨a, ha⟩ := List.exists_head?_of_ne_nil (hne x.1 (memW (Or.inl x.2)))
      refine ⟨a, (hXs x.1 x.2).1 a ha, ?_⟩
      simp only [blk, List.head?_append, ha, Option.some_or]
    · obtain ⟨a, ha⟩ := List.exists_head?_of_ne_nil (hne z.1 (memW (Or.inr (Or.inr z.2))))
      exact ⟨a, (hZs z.1 z.2).1 a ha, ha⟩
  have blk_last : ∀ i, ∃ b ∈ B, (blk i).getLast? = some b := by
    rintro (x | z)
    · obtain ⟨b, hb⟩ := List.exists_getLast?_of_ne_nil (hne _ (memW (Or.inr (Or.inl (hσY x)))))
      refine ⟨b, (hYs _ (hσY x)).2 b hb, ?_⟩
      simp only [blk, List.getLast?_append, hb, Option.some_or]
    · obtain ⟨b, hb⟩ := List.exists_getLast?_of_ne_nil (hne z.1 (memW (Or.inr (Or.inr z.2))))
      exact ⟨b, (hZs z.1 z.2).2 b hb, hb⟩
  -- the components of a block
  let comp : I → List V → Prop := fun i L => match i with
    | Sum.inl x => L = x.1 ∨ L = (σ x).1
    | Sum.inr z => L = z.1
  have comp_mem : ∀ i L, comp i L → L ∈ X ∪ Y ∪ Z := by
    rintro (x | z) L hL
    · rcases hL with rfl | rfl
      · exact memW (Or.inl x.2)
      · exact memW (Or.inr (Or.inl (hσY x)))
    · rw [show L = z.1 from hL]; exact memW (Or.inr (Or.inr z.2))
  have mem_blk : ∀ i v, v ∈ blk i → ∃ L, comp i L ∧ v ∈ L := by
    rintro (x | z) v hv
    · rcases List.mem_append.1 hv with h | h
      · exact ⟨x.1, Or.inl rfl, h⟩
      · exact ⟨(σ x).1, Or.inr rfl, h⟩
    · exact ⟨z.1, rfl, hv⟩
  have comp_inj : ∀ i j L, comp i L → comp j L → i = j := by
    rintro (x | z) (x' | z') L hi hj
    · rcases hi with rfl | rfl <;> rcases hj with h | h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact absurd (h ▸ hσY x') (hXnY _ x.2)
      · exact absurd (h ▸ hσY x) (hXnY _ x'.2)
      · exact congrArg Sum.inl (σ.injective (Subtype.ext h))
    · exfalso
      rw [show L = z'.1 from hj] at hi
      rcases hi with h | h
      · exact hXnZ _ x.2 (h ▸ z'.2)
      · exact hYnZ _ (hσY x) (h ▸ z'.2)
    · exfalso
      rw [show L = z.1 from hi] at hj
      rcases hj with h | h
      · exact hXnZ _ x'.2 (h ▸ z.2)
      · exact hYnZ _ (hσY x') (h ▸ z.2)
    · exact congrArg Sum.inr (Subtype.ext ((show L = z.1 from hi).symm.trans hj))
  have blk_disj : ∀ i j, i ≠ j → ∀ v ∈ blk i, v ∉ blk j := by
    intro i j hij v hvi hvj
    obtain ⟨L, hL, hvL⟩ := mem_blk i v hvi
    obtain ⟨L', hL', hvL'⟩ := mem_blk j v hvj
    by_cases hLL : L = L'
    · exact hij (comp_inj i j L hL (hLL ▸ hL'))
    · exact hdisj L (comp_mem i L hL) L' (comp_mem j L' hL') hLL v hvL hvL'
  have blk_nodup : ∀ i, (blk i).Nodup := by
    rintro (x | z)
    · refine List.nodup_append.2 ⟨hnd _ (memW (Or.inl x.2)), hnd _ (memW (Or.inr (Or.inl (hσY x)))),
        fun a ha b hb hab => ?_⟩
      subst hab
      have hne' : x.1 ≠ (σ x).1 := fun h => hXnY _ x.2 (h ▸ hσY x)
      exact hdisj _ (memW (Or.inl x.2)) _ (memW (Or.inr (Or.inl (hσY x)))) hne' a ha hb
    · exact hnd _ (memW (Or.inr (Or.inr z.2)))
  -- the digraph on blocks
  let D : Digraph I := ⟨fun i j => i ≠ j ∧ r (blk i) (blk j)⟩
  have hcardI : Fintype.card I = #X + #Z := by
    simp only [I, Fintype.card_sum, Fintype.card_coe]
  have hmN : (Fintype.card I : ℝ) ≤ N := by rw [hcardI]; exact_mod_cast hm
  have hlow : (1 / 2 + α / 2) * (Fintype.card I : ℝ) ≤ (1 / 2 + α) * N - 1 := by nlinarith
  have hout : ∀ i, (1 / 2 + α / 2) * (Fintype.card I : ℝ) ≤ outDegree D i := by
    intro i
    obtain ⟨b, hbB, hb⟩ := blk_last i
    obtain ⟨S, hSA, hS, hSw⟩ := hdB b hbB
    let f : {w // w ∈ S} → I := fun w => Sum.inl ⟨[w.1], (hSw w.1 w.2).1⟩
    have hf : Function.Injective f := by
      intro w w' h
      have h' := congrArg Subtype.val (Sum.inl_injective h)
      simp only [List.cons.injEq, and_true] at h'
      exact Subtype.ext h'
    have hsub : univ.image f ⊆ insert i (univ.filter fun j => D.Adj i j) := by
      intro j hj
      obtain ⟨w, -, rfl⟩ := mem_image.1 hj
      by_cases hij : i = f w
      · exact hij ▸ mem_insert_self _ _
      · refine mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, hij, b, hb, w.1, rfl, ?_⟩)
        exact (hSw w.1 w.2).2
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_coe] at h1
    have h2 := card_insert_le i (univ.filter fun j => D.Adj i j)
    have h4 : #(univ.filter fun j => D.Adj i j) = outDegree D i := by
      unfold outDegree; congr 1; ext j; simp
    have h3 : (#S : ℝ) ≤ outDegree D i + 1 := by
      rw [← h4]; exact_mod_cast h1.trans h2
    linarith
  have hin : ∀ j, (1 / 2 + α / 2) * (Fintype.card I : ℝ) ≤ inDegree D j := by
    intro j
    obtain ⟨a, haA, ha⟩ := blk_head j
    obtain ⟨S, hSB, hS, hSw⟩ := hdA a haA
    let f : {w // w ∈ S} → I := fun w => Sum.inl (σ.symm ⟨[w.1], (hSw w.1 w.2).1⟩)
    have hf : Function.Injective f := by
      intro w w' h
      have h' := congrArg Subtype.val (σ.symm.injective (Sum.inl_injective h))
      simp only [List.cons.injEq, and_true] at h'
      exact Subtype.ext h'
    have hlast : ∀ w : {w // w ∈ S}, (blk (f w)).getLast? = some w.1 := by
      intro w
      simp only [f, blk, Equiv.apply_symm_apply, List.getLast?_append, List.getLast?_singleton,
        Option.some_or]
    have hsub : univ.image f ⊆ insert j (univ.filter fun i => D.Adj i j) := by
      intro i hi
      obtain ⟨w, -, rfl⟩ := mem_image.1 hi
      by_cases hij : f w = j
      · exact hij ▸ mem_insert_self _ _
      · refine mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, hij, w.1, hlast w, a, ha, ?_⟩)
        exact (hSw w.1 w.2).2.symm
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_coe] at h1
    have h2 := card_insert_le j (univ.filter fun i => D.Adj i j)
    have h4 : #(univ.filter fun i => D.Adj i j) = inDegree D j := by
      unfold inDegree inNeighbours; congr 1; ext i; simp
    have h3 : (#S : ℝ) ≤ inDegree D j + 1 := by
      rw [← h4]; exact_mod_cast h1.trans h2
    linarith
  have hN₁I : N₁ ≤ Fintype.card I := by
    obtain ⟨b, hb⟩ := hBne
    obtain ⟨S, -, hS, hSw⟩ := hdB b hb
    have hSX : #S ≤ #X := by
      have := card_le_card (show S.image (fun w => [w]) ⊆ X from fun L hL => by
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hL; exact (hSw w hw).1)
      rwa [card_image_of_injective _ List.singleton_injective] at this
    have : (N₁ : ℝ) ≤ #S := by
      have : (2 * N₁ : ℝ) ≤ N := by exact_mod_cast (Nat.le_add_right _ _).trans hN
      nlinarith
    have : N₁ ≤ #S := by exact_mod_cast this
    omega
  obtain ⟨TI, x₀, hTnd, hTall, hThead, hTch⟩ := hN₁ D hN₁I hin hout
  -- the cycle
  obtain ⟨rest, rfl⟩ : ∃ rest, TI = x₀ :: rest := by
    cases TI with
    | nil => simp at hThead
    | cons y rest =>
      simp only [List.head?_cons, Option.some.injEq] at hThead
      exact ⟨rest, by rw [hThead]⟩
  set T := ((x₀ :: rest).map blk).flatten with hT
  have hblk_mem : ∀ i, blk i ∈ (x₀ :: rest).map blk := fun i => List.mem_map_of_mem (hTall i)
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · -- `T` has no repetitions
    refine List.nodup_flatten.2 ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
      exact blk_nodup i
    · refine List.pairwise_map.2 (hTnd.imp fun {i j} hij => ?_)
      exact fun v hv hv' => blk_disj i j hij v hv hv'
  · intro v
    obtain ⟨L, hL, hvL⟩ := hcov v
    rcases mem_union.1 hL with hL | hLZ
    · rcases mem_union.1 hL with hLX | hLY
      · exact List.mem_flatten.2 ⟨_, hblk_mem (Sum.inl ⟨L, hLX⟩), List.mem_append_left _ hvL⟩
      · refine List.mem_flatten.2 ⟨_, hblk_mem (Sum.inl (σ.symm ⟨L, hLY⟩)), ?_⟩
        simp only [blk, Equiv.apply_symm_apply]
        exact List.mem_append_right _ hvL
    · exact List.mem_flatten.2 ⟨_, hblk_mem (Sum.inr ⟨L, hLZ⟩), hvL⟩
  · -- the cyclic chain
    have hR : ∀ i, (blk i).IsChain (fun u v => E u v ∨ H.Adj u v) := by
      rintro (x | z)
      · refine List.isChain_append.2 ⟨(hch _ (memW (Or.inl x.2))).imp fun _ _ h => Or.inl h,
          (hch _ (memW (Or.inr (Or.inl (hσY x))))).imp fun _ _ h => Or.inl h, ?_⟩
        intro a ha b hb
        obtain ⟨a', ha', b', hb', hab⟩ := hσ x
        have e1 : a = a' := Option.some_inj.1 ((Option.mem_def.1 ha).symm.trans ha')
        have e2 : b = b' := Option.some_inj.1 ((Option.mem_def.1 hb).symm.trans hb')
        subst e1 e2
        exact Or.inr hab
      · exact (hch _ (memW (Or.inr (Or.inr z.2)))).imp fun _ _ h => Or.inl h
    have hch2 : (((x₀ :: rest ++ [x₀]).map blk).flatten).IsChain
        (fun u v => E u v ∨ H.Adj u v) := by
      rw [List.isChain_flatten (by
        intro h; obtain ⟨i, -, hi⟩ := List.mem_map.1 h; exact blk_ne i hi)]
      refine ⟨fun l hl => ?_, ?_⟩
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl; exact hR i
      · rw [List.isChain_map]
        refine hTch.imp fun i j hij => ?_
        intro a ha b hb
        obtain ⟨-, a', ha', b', hb', hab⟩ := hij
        have e1 : a = a' := Option.some_inj.1 ((Option.mem_def.1 ha).symm.trans ha')
        have e2 : b = b' := Option.some_inj.1 ((Option.mem_def.1 hb).symm.trans hb')
        subst e1 e2
        exact Or.inr hab
    have hflat : ((x₀ :: rest ++ [x₀]).map blk).flatten = T ++ blk x₀ := by
      simp [hT, List.flatten_append]
    rw [hflat] at hch2
    have htake : T.take 1 = (blk x₀).take 1 := by
      rw [hT, List.map_cons, List.flatten_cons]
      exact List.take_append_of_le_length (by
        have := blk_ne x₀
        cases h : blk x₀ with
        | nil => exact absurd h this
        | cons _ _ => simp)
    show (T ++ T.take 1).IsChain _
    rw [htake]
    exact hch2.prefix ((List.prefix_append_right_inj T).2 (List.take_prefix 1 _))
  · intro L hL
    rcases mem_union.1 hL with hL | hLZ
    · rcases mem_union.1 hL with hLX | hLY
      · exact (List.prefix_append L _).isInfix.trans
          (List.infix_of_mem_flatten (hblk_mem (Sum.inl ⟨L, hLX⟩)))
      · have : L <:+: blk (Sum.inl (σ.symm ⟨L, hLY⟩)) := by
          simp only [blk, Equiv.apply_symm_apply]
          exact (List.suffix_append _ L).isInfix
        exact this.trans (List.infix_of_mem_flatten (hblk_mem (Sum.inl (σ.symm ⟨L, hLY⟩))))
    · exact List.infix_of_mem_flatten (hblk_mem (Sum.inr ⟨L, hLZ⟩))

end CKLOT
