/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipBalanced
public import CKLOTTwoCliques.TwoCliques.Framework

/-!
# Weak frameworks, pre-frameworks and bi-frameworks (CKLOT, §4.2, Lemma 4.2.4)

Partition `A, A₀, B, B₀` (`IsPart4`), `A' = A ∪ A₀`, `B' = B ∪ B₀`, `n = |V|`; `e(X) ≤ εn²` is
written `|pairs G X X| ≤ 2εn²`.

* `IsPreFramework F G ε ε' K D A A₀ B B₀`: (WF1)–(WF5) (and `G ≤ F`);
* `IsWeakFramework`: also (WF6) (`2 d_G(v, own side) ≤ d_G(v)`);
* `IsBiFramework G ε ε' K D A A₀ B B₀`: (BFR1)–(BFR7).

`exists_weakFramework` (**Lemma 4.2.4**), with the memoir's `√ε` replaced by a parameter `t`
(`ε ≤ t²`) and `ε^{1/3}` by any `ε₁` with `800εn + 8tn + 2K ≤ ε₁ n` and `2ε ≤ ε₁`. The proof
follows the memoir: maximise the number of crossing pairs over the partitions that differ from the
given bipartition only on the set `S` of vertices with `≥ tn` neighbours on their own side, then
move the vertices of high internal `F`-degree and trim to `|A| = |B| ∈ Kℕ`.
-/

@[expose] public section

namespace CKLOT

open OverfullWork.PrunedCore Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- (WF1)–(WF5) (pre-framework), with `G ≤ F`. -/
structure IsPreFramework (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj]
    (ε ε' : ℝ) (K D : ℕ) (A A₀ B B₀ : Finset V) : Prop where
  part : IsPart4 A A₀ B B₀
  le : G ≤ F
  bal : IsBalanced G D A A₀ B B₀
  eA : (#(pairs G (A ∪ A₀) (A ∪ A₀)) : ℝ) ≤ 2 * ε * (Fintype.card V : ℝ) ^ 2
  eB : (#(pairs G (B ∪ B₀) (B ∪ B₀)) : ℝ) ≤ 2 * ε * (Fintype.card V : ℝ) ^ 2
  card_eq : #A = #B
  dvd : K ∣ #A
  small : ((#A₀ + #B₀ : ℕ) : ℝ) ≤ ε * Fintype.card V
  intA : ∀ v ∈ A, (neighboursIn F (A ∪ A₀) v : ℝ) ≤ ε' * Fintype.card V
  intB : ∀ v ∈ B, (neighboursIn F (B ∪ B₀) v : ℝ) ≤ ε' * Fintype.card V

/-- (WF1)–(WF6) (weak framework). -/
structure IsWeakFramework (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj]
    (ε ε' : ℝ) (K D : ℕ) (A A₀ B B₀ : Finset V) : Prop
    extends IsPreFramework F G ε ε' K D A A₀ B B₀ where
  halfA : ∀ v ∈ A ∪ A₀, 2 * neighboursIn G (A ∪ A₀) v ≤ G.degree v
  halfB : ∀ v ∈ B ∪ B₀, 2 * neighboursIn G (B ∪ B₀) v ≤ G.degree v

/-- (BFR1)–(BFR7) (bi-framework). -/
structure IsBiFramework (G : SimpleGraph V) [DecidableRel G.Adj] (ε ε' : ℝ) (K D : ℕ)
    (A A₀ B B₀ : Finset V) : Prop where
  part : IsPart4 A A₀ B B₀
  bal : IsBalanced G D A A₀ B B₀
  eA : (#(pairs G (A ∪ A₀) (A ∪ A₀)) : ℝ) ≤ 2 * ε * (Fintype.card V : ℝ) ^ 2
  eB : (#(pairs G (B ∪ B₀) (B ∪ B₀)) : ℝ) ≤ 2 * ε * (Fintype.card V : ℝ) ^ 2
  card_eq : #A = #B
  dvd : K ∣ #A
  b_le_a : #B₀ ≤ #A₀
  small : ((#A₀ + #B₀ : ℕ) : ℝ) ≤ ε * Fintype.card V
  intA : ∀ v ∈ A, (neighboursIn G (A ∪ A₀) v : ℝ) ≤ ε' * Fintype.card V
  intB : ∀ v ∈ B, (neighboursIn G (B ∪ B₀) v : ℝ) ≤ ε' * Fintype.card V
  noA0B0 : ∀ x ∈ A₀, ∀ y ∈ B₀, ¬ G.Adj x y
  halfA : ∀ v ∈ A ∪ A₀, (neighboursIn G (A ∪ A₀) v : ℝ) ≤ G.degree v / 2 + ε * Fintype.card V
  halfB : ∀ v ∈ B ∪ B₀, (neighboursIn G (B ∪ B₀) v : ℝ) ≤ G.degree v / 2 + ε * Fintype.card V

/-! ### Auxiliary counting -/

theorem neighboursIn_mono_graph {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G ≤ H) (X : Finset V) (v : V) : neighboursIn G X v ≤ neighboursIn H X v := by
  unfold neighboursIn
  refine card_le_card fun w hw => ?_
  simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hw ⊢
  exact ⟨h hw.1, hw.2⟩

theorem neighboursIn_union_le_card (G : SimpleGraph V) [DecidableRel G.Adj] (P Q : Finset V) (v : V) :
    neighboursIn G (P ∪ Q) v ≤ neighboursIn G P v + #Q := by
  have h1 : neighboursIn G (P ∪ Q) v ≤ neighboursIn G P v + neighboursIn G Q v := by
    unfold neighboursIn
    calc #((G.neighborFinset v).filter fun y => y ∈ P ∪ Q)
        ≤ #(((G.neighborFinset v).filter fun y => y ∈ P) ∪
            ((G.neighborFinset v).filter fun y => y ∈ Q)) := by
          refine card_le_card fun w hw => ?_
          simp only [mem_filter, mem_union] at hw ⊢
          tauto
      _ ≤ _ := card_union_le _ _
  exact h1.trans (Nat.add_le_add_left (DenseHamDecomp.neighboursIn_le_card G Q v) _)

/-- At most `2tn` vertices of `X` have `≥ tn` neighbours in `X` if `|pairs X X| ≤ 2t²n²`. -/
theorem card_heavy_le (G : SimpleGraph V) [DecidableRel G.Adj] {X : Finset V} {t : ℝ}
    (ht : 0 < t)
    (h : (#(pairs G X X) : ℝ) ≤ 2 * t ^ 2 * (Fintype.card V : ℝ) ^ 2) :
    (#(X.filter fun v => t * Fintype.card V ≤ (neighboursIn G X v : ℝ)) : ℝ) ≤
      2 * t * Fintype.card V := by
  set n : ℝ := (Fintype.card V : ℝ)
  rcases (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ n).eq_or_lt with hn | hn
  · have : Fintype.card V = 0 := by exact_mod_cast hn.symm
    have h0 : #(X.filter fun v => t * Fintype.card V ≤ (neighboursIn G X v : ℝ)) = 0 := by
      apply Nat.eq_zero_of_le_zero
      calc _ ≤ #(univ : Finset V) := card_le_univ _
        _ = 0 := by rw [card_univ, this]
    rw [h0]; simp only [Nat.cast_zero]; exact mul_nonneg (by linarith) hn.le
  · have h1 := card_filter_mul_le G X X (t * n)
    have htn : 0 < t * n := mul_pos ht hn
    have h2 : (#(X.filter fun v => t * n ≤ (neighboursIn G X v : ℝ)) : ℝ) * (t * n) ≤
        (2 * t * n) * (t * n) := by nlinarith
    exact le_of_mul_le_mul_right h2 htn

/-- `|pairs X X| + |pairs Xᶜ Xᶜ| + 2|pairs X Xᶜ| = ∑ deg`. -/
theorem pairs_inside_add (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    #(pairs G X X) + #(pairs G Xᶜ Xᶜ) + 2 * #(pairs G X Xᶜ) = ∑ v, G.degree v := by
  have h1 := card_pairs_self_add_compl G X
  have h2 := card_pairs_self_add_compl G Xᶜ
  rw [compl_compl] at h2
  have h3 := card_pairs_comm G X Xᶜ
  rw [← sum_add_sum_compl X]
  omega

/-- The switching step of Lemma 4.2.4: among the partitions agreeing with `S₁` outside `S`, one
maximising the crossing pairs; there no vertex of `S` has more neighbours on its own side. -/
theorem exists_switched (G : SimpleGraph V) [DecidableRel G.Adj] (S₁ S : Finset V) :
    ∃ X : Finset V, (∀ v, v ∉ S → (v ∈ X ↔ v ∈ S₁)) ∧
      #(pairs G S₁ S₁ᶜ) ≤ #(pairs G X Xᶜ) ∧
      (∀ v ∈ S, v ∈ X → neighboursIn G X v ≤ neighboursIn G Xᶜ v) ∧
      (∀ v ∈ S, v ∉ X → neighboursIn G Xᶜ v ≤ neighboursIn G X v) := by
  set Fam := S.powerset.image fun T => (S₁ \ S) ∪ T
  have hS₁ : S₁ ∈ Fam := by
    refine mem_image.2 ⟨S₁ ∩ S, mem_powerset.2 inter_subset_right, ?_⟩
    ext v; simp only [mem_union, mem_sdiff, mem_inter]; tauto
  obtain ⟨X, hX, hmax⟩ := exists_max_image Fam (fun X => #(pairs G X Xᶜ)) ⟨S₁, hS₁⟩
  obtain ⟨T, hT, rfl⟩ := mem_image.1 hX
  rw [mem_powerset] at hT
  refine ⟨(S₁ \ S) ∪ T, fun v hv => ?_, hmax S₁ hS₁, fun v hvS hvX => ?_, fun v hvS hvX => ?_⟩
  · simp only [mem_union, mem_sdiff]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact absurd (hT h) hv
    · intro h; exact Or.inl ⟨h, hv⟩
  · set X := (S₁ \ S) ∪ T
    have hmem : X.erase v ∈ Fam := by
      refine mem_image.2 ⟨T.erase v, mem_powerset.2 ((erase_subset _ _).trans hT), ?_⟩
      ext w
      simp only [X, mem_union, mem_sdiff, mem_erase]
      constructor
      · rintro (h | h)
        · exact ⟨fun hw => h.2 (hw ▸ hvS), Or.inl h⟩
        · exact ⟨h.1, Or.inr h.2⟩
      · rintro ⟨hne, h | h⟩
        · exact Or.inl h
        · exact Or.inr ⟨hne, h⟩
    have h1 := card_pairs_erase G X hvX
    have h2 := hmax _ hmem
    rw [neighboursIn_erase_self] at h1
    omega
  · set X := (S₁ \ S) ∪ T
    have hvc : v ∈ Xᶜ := mem_compl.2 hvX
    have hmem : insert v X ∈ Fam := by
      refine mem_image.2 ⟨insert v T, mem_powerset.2 (insert_subset hvS hT), ?_⟩
      ext w
      simp only [X, mem_union, mem_sdiff, mem_insert]
      tauto
    have h1 := card_pairs_erase G Xᶜ hvc
    have hc : Xᶜ.erase v = (insert v X)ᶜ := by
      ext w; simp only [mem_erase, mem_compl, mem_insert]; tauto
    rw [neighboursIn_erase_self, hc, card_pairs_compl_comm, compl_compl] at h1
    have h2 := hmax _ hmem
    have h3 := card_pairs_comm G Xᶜ X
    omega

/-- **Lemma 4.2.4** (weak framework from an `ε`-bipartite graph), explicit constants. -/
theorem exists_weakFramework {F G : SimpleGraph V} [DecidableRel F.Adj] [DecidableRel G.Adj]
    {ε t ε' ε₁ : ℝ} {K D : ℕ} (hK : 0 < K) (ht : 0 < t) (hε : 0 ≤ ε) (hεt : ε ≤ t ^ 2)
    (ht' : 5 * t ≤ ε') (hD : 10 * t * Fintype.card V ≤ D) (hDn : (Fintype.card V : ℝ) ≤ 200 * D)
    (hε₁ : 800 * ε * Fintype.card V + 8 * t * Fintype.card V + 2 * K ≤ ε₁ * Fintype.card V)
    (hε₁' : 2 * ε ≤ ε₁) (hF : IsEpsBipartite F ε) (hGF : G ≤ F)
    (hreg : G.IsRegularOfDegree D) :
    ∃ A A₀ B B₀ : Finset V, IsWeakFramework F G ε₁ ε' K D A A₀ B B₀ := by
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨S₁, -, hS₁A, hS₁B⟩ := hF
  have hε2 : 2 * ε * n ^ 2 ≤ 2 * t ^ 2 * n ^ 2 := by
    have : 0 ≤ n ^ 2 := by positivity
    nlinarith
  set SA := S₁.filter fun v => t * n ≤ (neighboursIn F S₁ v : ℝ)
  set SB := S₁ᶜ.filter fun v => t * n ≤ (neighboursIn F S₁ᶜ v : ℝ)
  set S := SA ∪ SB
  have hSA : (#SA : ℝ) ≤ 2 * t * n := card_heavy_le F ht (hS₁A.trans hε2)
  have hSB : (#SB : ℝ) ≤ 2 * t * n := card_heavy_le F ht (hS₁B.trans hε2)
  have hS : (#S : ℝ) ≤ 4 * t * n := by
    have := card_union_le SA SB
    have : (#S : ℝ) ≤ #SA + #SB := by exact_mod_cast this
    linarith
  obtain ⟨X, hXout, hXmax, hXin, hXcin⟩ := exists_switched G S₁ S
  -- vertices outside `S` have small internal `F`-degree
  have hlowA : ∀ v ∈ X, v ∉ S → (neighboursIn F X v : ℝ) < 5 * t * n := by
    intro v hvX hvS
    have hv1 : v ∈ S₁ := (hXout v hvS).1 hvX
    have hlt : (neighboursIn F S₁ v : ℝ) < t * n := by
      by_contra h; push_neg at h
      exact hvS (mem_union_left _ (mem_filter.2 ⟨hv1, h⟩))
    have hsub : X ⊆ S₁ ∪ S := by
      intro w hw
      by_cases hwS : w ∈ S
      · exact mem_union_right _ hwS
      · exact mem_union_left _ ((hXout w hwS).1 hw)
    have h1 := (neighboursIn_mono F hsub v).trans (neighboursIn_union_le_card F S₁ S v)
    have : (neighboursIn F X v : ℝ) ≤ neighboursIn F S₁ v + #S := by exact_mod_cast h1
    linarith
  have hlowB : ∀ v ∈ Xᶜ, v ∉ S → (neighboursIn F Xᶜ v : ℝ) < 5 * t * n := by
    intro v hvX hvS
    have hv1 : v ∈ S₁ᶜ := by
      rw [mem_compl] at hvX ⊢; exact fun h => hvX ((hXout v hvS).2 h)
    have hlt : (neighboursIn F S₁ᶜ v : ℝ) < t * n := by
      by_contra h; push_neg at h
      exact hvS (mem_union_right _ (mem_filter.2 ⟨hv1, h⟩))
    have hsub : Xᶜ ⊆ S₁ᶜ ∪ S := by
      intro w hw
      by_cases hwS : w ∈ S
      · exact mem_union_right _ hwS
      · refine mem_union_left _ (mem_compl.2 fun h => (mem_compl.1 hw) ((hXout w hwS).2 h))
    have h1 := (neighboursIn_mono F hsub v).trans (neighboursIn_union_le_card F S₁ᶜ S v)
    have : (neighboursIn F Xᶜ v : ℝ) ≤ neighboursIn F S₁ᶜ v + #S := by exact_mod_cast h1
    linarith
  -- few edges inside the sides
  have hsumdeg : ∑ v, G.degree v = Fintype.card V * D := by
    rw [sum_congr rfl fun v _ => hreg v, sum_const, card_univ, smul_eq_mul]
  have hin : (#(pairs G X X) : ℝ) + #(pairs G Xᶜ Xᶜ) ≤ 4 * ε * n ^ 2 := by
    have h1 := pairs_inside_add G X
    have h2 := pairs_inside_add G S₁
    have hle1 := card_le_card (pairs_mono hGF S₁ S₁)
    have hle2 := card_le_card (pairs_mono hGF S₁ᶜ S₁ᶜ)
    have : #(pairs G X X) + #(pairs G Xᶜ Xᶜ) ≤ #(pairs G S₁ S₁) + #(pairs G S₁ᶜ S₁ᶜ) := by
      omega
    have : (#(pairs G X X) : ℝ) + #(pairs G Xᶜ Xᶜ) ≤
        #(pairs F S₁ S₁) + #(pairs F S₁ᶜ S₁ᶜ) := by exact_mod_cast this.trans (by omega)
    linarith
  -- the sides have almost equal sizes
  have hdiff : ((#X : ℝ) - #Xᶜ) * D = (#(pairs G X X) : ℝ) - #(pairs G Xᶜ Xᶜ) := by
    have h := pairs_self_sub_compl G X
    rw [sum_congr rfl fun v _ => (show (G.degree v : ℤ) = D by rw [hreg v]),
      sum_congr rfl fun v _ => (show (G.degree v : ℤ) = D by rw [hreg v])] at h
    simp only [sum_const, nsmul_eq_mul] at h
    have h' : ((#(pairs G X X) : ℤ) - #(pairs G Xᶜ Xᶜ) : ℝ) =
        ((#X : ℤ) * (D : ℤ) - (#Xᶜ : ℤ) * (D : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have hgap1 : ((#X : ℝ) - #Xᶜ) ≤ 800 * ε * n := by
    rcases hn0.eq_or_lt with hn | hn
    · have : Fintype.card V = 0 := by
        exact_mod_cast (show ((Fintype.card V : ℕ) : ℝ) = 0 from hn.symm)
      have hX0 : #X = 0 := Nat.eq_zero_of_le_zero (this ▸ card_le_univ X)
      have hXc0 : #Xᶜ = 0 := Nat.eq_zero_of_le_zero (this ▸ card_le_univ Xᶜ)
      rw [hX0, hXc0, ← hn]; simp
    · have hDpos : (0 : ℝ) < D := by linarith
      have hp : (0 : ℝ) ≤ #(pairs G Xᶜ Xᶜ) := Nat.cast_nonneg _
      have key : ((#X : ℝ) - #Xᶜ) * D ≤ 4 * ε * n ^ 2 := by linarith
      have : 4 * ε * n ^ 2 ≤ 800 * ε * n * D := by
        have : 0 ≤ ε * n := mul_nonneg hε hn0
        nlinarith
      exact le_of_mul_le_mul_right (key.trans this) hDpos
  have hgap2 : ((#Xᶜ : ℝ) - #X) ≤ 800 * ε * n := by
    rcases hn0.eq_or_lt with hn | hn
    · have : Fintype.card V = 0 := by
        exact_mod_cast (show ((Fintype.card V : ℕ) : ℝ) = 0 from hn.symm)
      have hX0 : #X = 0 := Nat.eq_zero_of_le_zero (this ▸ card_le_univ X)
      have hXc0 : #Xᶜ = 0 := Nat.eq_zero_of_le_zero (this ▸ card_le_univ Xᶜ)
      rw [hX0, hXc0, ← hn]; simp
    · have hDpos : (0 : ℝ) < D := by linarith
      have hp : (0 : ℝ) ≤ #(pairs G X X) := Nat.cast_nonneg _
      have key : ((#Xᶜ : ℝ) - #X) * D ≤ 4 * ε * n ^ 2 := by linarith
      have : 4 * ε * n ^ 2 ≤ 800 * ε * n * D := by
        have : 0 ≤ ε * n := mul_nonneg hε hn0
        nlinarith
      exact le_of_mul_le_mul_right (key.trans this) hDpos
  -- the vertices of high internal `F`-degree
  set A'₀ := X.filter fun v => ε' * n < (neighboursIn F X v : ℝ)
  set B'₀ := Xᶜ.filter fun v => ε' * n < (neighboursIn F Xᶜ v : ℝ)
  have hA'₀S : A'₀ ⊆ S := by
    intro v hv
    rw [mem_filter] at hv
    by_contra hvS
    have := hlowA v hv.1 hvS
    have := mul_le_mul_of_nonneg_right ht' hn0
    linarith
  have hB'₀S : B'₀ ⊆ S := by
    intro v hv
    rw [mem_filter] at hv
    by_contra hvS
    have := hlowB v hv.1 hvS
    have := mul_le_mul_of_nonneg_right ht' hn0
    linarith
  have hA'₀c : (#A'₀ : ℝ) ≤ 4 * t * n := (Nat.cast_le.2 (card_le_card hA'₀S)).trans hS
  have hB'₀c : (#B'₀ : ℝ) ≤ 4 * t * n := (Nat.cast_le.2 (card_le_card hB'₀S)).trans hS
  set p := #(X \ A'₀)
  set q := #(Xᶜ \ B'₀)
  set M := K * (min p q / K)
  have hMp : M ≤ p := (Nat.mul_div_le _ _).trans (min_le_left _ _)
  have hMq : M ≤ q := (Nat.mul_div_le _ _).trans (min_le_right _ _)
  have hMlo : min p q < M + K := by
    have := Nat.div_add_mod (min p q) K
    have := Nat.mod_lt (min p q) hK
    simp only [M]; linarith
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hMp
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hMq
  have hAX : A ⊆ X := hAsub.trans sdiff_subset
  have hBX : B ⊆ Xᶜ := hBsub.trans sdiff_subset
  have hAA₀ : A ∪ (X \ A) = X := union_sdiff_of_subset hAX
  have hBB₀ : B ∪ (Xᶜ \ B) = Xᶜ := union_sdiff_of_subset hBX
  have hP : IsPart4 A (X \ A) B (Xᶜ \ B) :=
    ⟨disjoint_sdiff, disjoint_sdiff, by rw [hAA₀, hBB₀]⟩
  refine ⟨A, X \ A, B, Xᶜ \ B, ?_⟩
  have hcardX : #X + #Xᶜ = Fintype.card V := card_add_card_compl X
  have hp_eq : p + #A'₀ = #X := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hq_eq : q + #B'₀ = #Xᶜ := card_sdiff_add_card_eq_card (filter_subset _ _)
  refine ⟨⟨hP, hGF, ?_, ?_, ?_, by rw [hAcard, hBcard], ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- (WF2)
    refine isBalanced_of_degrees (D' := D) hP (by rw [hAcard, hBcard]) (fun v _ => hreg v)
      fun v _ => hreg v
  · rw [hAA₀]
    have : (0 : ℝ) ≤ #(pairs G Xᶜ Xᶜ) := Nat.cast_nonneg _
    have : 4 * ε * n ^ 2 ≤ 2 * ε₁ * n ^ 2 := by
      have : 0 ≤ n ^ 2 := by positivity
      nlinarith
    linarith
  · rw [hBB₀]
    have : (0 : ℝ) ≤ #(pairs G X X) := Nat.cast_nonneg _
    have : 4 * ε * n ^ 2 ≤ 2 * ε₁ * n ^ 2 := by
      have : 0 ≤ n ^ 2 := by positivity
      nlinarith
    linarith
  · rw [hAcard]; exact Nat.dvd_mul_right _ _
  · -- (WF4): `a + b = n - 2M`
    have hA0 : #(X \ A) = #X - M := by rw [card_sdiff_of_subset hAX, hAcard]
    have hB0 : #(Xᶜ \ B) = #Xᶜ - M := by rw [card_sdiff_of_subset hBX, hBcard]
    have hMX : M ≤ #X := hMp.trans (by omega)
    have hMXc : M ≤ #Xᶜ := hMq.trans (by omega)
    have hsum : #(X \ A) + #(Xᶜ \ B) + 2 * M = Fintype.card V := by omega
    have hmin : (Fintype.card V : ℝ) - 2 * (min p q : ℕ) ≤ 800 * ε * n + 8 * t * n := by
      rcases le_total p q with hpq | hpq
      · rw [min_eq_left hpq]
        have : (p : ℝ) + #A'₀ = #X := by exact_mod_cast hp_eq
        have : (#X : ℝ) + #Xᶜ = n := by
          show (#X : ℝ) + #Xᶜ = (Fintype.card V : ℝ); exact_mod_cast hcardX
        linarith
      · rw [min_eq_right hpq]
        have : (q : ℝ) + #B'₀ = #Xᶜ := by exact_mod_cast hq_eq
        have : (#X : ℝ) + #Xᶜ = n := by
          show (#X : ℝ) + #Xᶜ = (Fintype.card V : ℝ); exact_mod_cast hcardX
        linarith
    have hMlo' : ((min p q : ℕ) : ℝ) < M + K := by exact_mod_cast hMlo
    have hsum' : ((#(X \ A) + #(Xᶜ \ B) : ℕ) : ℝ) + 2 * M = n := by
      show _ = (Fintype.card V : ℝ); exact_mod_cast hsum
    linarith
  · intro v hv
    rw [hAA₀]
    have hv' := hAsub hv
    rw [mem_sdiff, mem_filter] at hv'
    push_neg at hv'
    exact hv'.2 hv'.1
  · intro v hv
    rw [hBB₀]
    have hv' := hBsub hv
    rw [mem_sdiff, mem_filter] at hv'
    push_neg at hv'
    exact hv'.2 hv'.1
  · -- (WF6) on `A'`
    intro v hv
    rw [hAA₀] at hv ⊢
    rw [hreg v]
    by_cases hvS : v ∈ S
    · have h1 := hXin v hvS hv
      have h2 := degree_eq_add G X v
      rw [hreg v] at h2
      omega
    · have h1 := hlowA v hv hvS
      have h2 : (neighboursIn G X v : ℝ) ≤ neighboursIn F X v := by
        exact_mod_cast neighboursIn_mono_graph hGF X v
      have : (2 * neighboursIn G X v : ℕ) ≤ (D : ℝ) := by push_cast; linarith
      exact_mod_cast this
  · -- (WF6) on `B'`
    intro v hv
    rw [hBB₀] at hv ⊢
    rw [hreg v]
    by_cases hvS : v ∈ S
    · have h1 := hXcin v hvS (mem_compl.1 hv)
      have h2 := degree_eq_add G X v
      rw [hreg v] at h2
      omega
    · have h1 := hlowB v hv hvS
      have h2 : (neighboursIn G Xᶜ v : ℝ) ≤ neighboursIn F Xᶜ v := by
        exact_mod_cast neighboursIn_mono_graph hGF Xᶜ v
      have : (2 * neighboursIn G Xᶜ v : ℕ) ≤ (D : ℝ) := by push_cast; linarith
      exact_mod_cast this

end CKLOT
