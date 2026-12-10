/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipLemma461Core
public import CKLOTBipartite.BipSegCycle

/-!
# Lemma 4.6.1 (approximate decomposition, bipartite case)

`lemma_4_6_1`: let `(A, A₀, B, B₀)` be a partition with clusters `A_1, …, A_K` of `A` and
`B_1, …, B_K` of `B` of size `m` (a `(K, m, ε₀)`-partition, `K` even), `G` a graph which is almost
complete between every `A_a` and `B_b` (degrees `≥ δ`), and `J s`
(`s = (j, τ, w) ∈ Fin (K/2) × [K]⁴ × Fin c`) pairwise edge-disjoint `τ`-balanced exceptional
systems in `G`, each covering at most `ℓ` vertices, every vertex of `A ∪ B` covered by at most
`U₁` of them. Then `G` has edge-disjoint Hamilton cycles `T s`, `T s ⊇ J s`.

This is the memoir's Lemma 4.6.1 with `μ = 0` (only lower degree bounds are needed) and with
the hierarchy `ε₀ ≪ 1/K ≪ ρ` replaced by the explicit numerical hypotheses of `bip_cyclic_core`.
Condition (c) (`|J_τ|` the same for all `τ`) is built into the indexing: every `τ` has
`(K/2) c` systems.

Proof: labellings of the `J s` (`exists_jLabel_of_bes`), `bip_cyclic_core` on `X = A ∪ B` with
the fictive arcs `J*_dir`, consistent presentations of the resulting Hamilton cycles
(`exists_consistent_segs`) and Proposition 5.5.1 (`prop_5_5_1`). The edge case `J s = ∅` (then
`V₀ = ∅`) uses the cycle of `bip_cyclic_core` directly.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

universe u

variable {V : Type*} [DecidableEq V]

/-- Lift a list of pairs to the subtype `{v // v ∈ S}`. -/
def liftP (S : Finset V) (l : List (V × V)) : List ({v // v ∈ S} × {v // v ∈ S}) :=
  l.filterMap fun e => if h : e.1 ∈ S ∧ e.2 ∈ S then some (⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else none

theorem mem_liftP {S : Finset V} {l : List (V × V)} {x : {v // v ∈ S} × {v // v ∈ S}} :
    x ∈ liftP S l ↔ ((x.1 : V), (x.2 : V)) ∈ l := by
  simp only [liftP, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    split_ifs at h with hS
    cases h
    exact he
  · intro h
    exact ⟨_, h, by simp⟩

theorem map_liftP (S : Finset V) : ∀ (l : List (V × V)), (∀ e ∈ l, e.1 ∈ S ∧ e.2 ∈ S) →
    (liftP S l).map (fun x => ((x.1 : V), (x.2 : V))) = l
  | [], _ => rfl
  | e :: l, h => by
    have he : e.1 ∈ S ∧ e.2 ∈ S := h e List.mem_cons_self
    have ih := map_liftP S l fun f hf => h f (List.mem_cons_of_mem _ hf)
    unfold liftP at ih ⊢
    rw [List.filterMap_cons, dif_pos he]
    exact congrArg₂ List.cons rfl ih

theorem nfPair_mem {S : List (Seg V)} {u v : V} (h : nfPair S u v) : u ∈ segL S ∧ v ∈ segL S := by
  have hsub : ∀ s ∈ S, ∀ x ∈ s.list, x ∈ segL S := by
    intro s hs x hx
    simp only [segL, List.mem_flatten, List.mem_map]
    exact ⟨_, ⟨s, hs, rfl⟩, hx⟩
  rcases h with ⟨s, hs, hp⟩ | ⟨s, t, hst, rfl, rfl⟩
  · have := mem_of_pair_infix hp
    exact ⟨hsub s hs u (List.mem_cons_of_mem _ this.1), hsub s hs v (List.mem_cons_of_mem _ this.2)⟩
  · have hm := mem_of_pair_infix hst
    have hs : s ∈ S := by
      rcases List.mem_append.1 hm.1 with h | h
      · exact h
      · exact List.mem_of_mem_take h
    have ht : t ∈ S := by
      rcases List.mem_append.1 hm.2 with h | h
      · exact h
      · exact List.mem_of_mem_take h
    refine ⟨hsub s hs _ ?_, hsub t ht _ (by simp [Seg.list])⟩
    have := getLast?_seg_list s
    exact List.mem_of_getLast? this

theorem card_subtype_filter [Fintype V] (S s : Finset V) (hs : s ⊆ S) (P : V → Prop) :
    #((s.subtype (· ∈ S)).filter fun x => P x.1) = #(s.filter P) := by
  refine card_bij (fun x _ => x.1) (fun x hx => ?_) (fun x _ y _ h => Subtype.ext h)
    (fun v hv => ?_)
  · rw [mem_filter, mem_subtype] at hx
    exact mem_filter.2 hx
  · rw [mem_filter] at hv
    exact ⟨⟨v, hs hv.1⟩, mem_filter.2 ⟨mem_subtype.2 hv.1, hv.2⟩, rfl⟩

set_option maxHeartbeats 8000000 in
/-- **Lemma 4.6.1.** -/
theorem lemma_4_6_1 (K n : ℕ) (hK : 0 < K) (hKe : Even K) (hn : n + 1 = 2 * K)
    (p ε : ℝ) (hp : 0 < p) (hp1 : p ≤ 1 / 16) (hε : 0 < ε) (hε' : ε ≤ 1 / 10240) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (c m r δ ℓ U₁ : ℕ) (η ρ ε₀ εP : ℝ) (A A₀ B B₀ : Finset V) (Acl Bcl : Fin K → Finset V)
      (J : Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c → Finset (List V)),
      IsPart4 A A₀ B B₀ → #A = #B → IsKMPartition K m εP A₀ B₀ Acl Bcl →
      clusterUnion Acl = A → clusterUnion Bcl = B → N ≤ m →
      (∀ a b, ∀ u ∈ Acl a, δ ≤ #((Bcl b).filter (G.Adj u ·))) →
      (∀ a b, ∀ w ∈ Bcl b, δ ≤ #((Acl a).filter (G.Adj · w))) →
      (∀ s, IsPathSys G.Adj (J s) ∧
        IsBES A A₀ B B₀ Acl Bcl s.2.1.1 s.2.1.2.1 s.2.1.2.2.1 s.2.1.2.2.2 ε₀ (J s)) →
      (∀ s s', s ≠ s' → ∀ u v, psAdj (J s) u v → ¬ psAdj (J s') u v) →
      (∀ v ∈ A ∪ B, #(univ.filter fun s => ∃ w, psAdj (J s) v w) ≤ U₁) →
      (∀ s, #(univ.filter fun v => ∃ w, psAdj (J s) v w) ≤ ℓ) →
      m + 4 * r ≤ 2 * δ → U₁ + 3 * ℓ < r →
      2 * r * (4 * (2 * ℓ)) + 2 * (2 * (K / 2 * (K ^ 4 * c)) * (2 * ℓ)) < r * m →
      2 * r ≤ δ → 0 ≤ η → (1 - η) * m ≤ ((δ - 2 * r : ℕ) : ℝ) → η ≤ ε ^ 2 / 16 →
      ((12 * K ^ 3 * c : ℕ) : ℝ) ≤ ε ^ 2 * p * m / 16 → ((4 * ℓ : ℕ) : ℝ) ≤ p * m / 16 →
      η + 2 * p + (2 * ((12 * K ^ 3 * c : ℕ) : ℝ) + 2) / m ≤ ρ / 8 → ρ ≤ 1 / 8 →
      ((K ^ 4 * c : ℕ) : ℝ) ≤ (1 - ρ) * m → 1024 / p ^ 2 ≤ m →
      (ℓ : ℝ) ≤ (p ^ 3 * ε / 32768) ^ 3 * (m / 2) →
      ∃ T : Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c → List V,
        (∀ s, (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ CycChain G.Adj (T s) ∧
          ∀ q ∈ J s, q <:+: T s ∨ q.reverse <:+: T s) ∧
        (∀ s s', s ≠ s' → ∀ u v, CycAdj (T s) u v → ¬ CycAdj (T s') u v) := by
  obtain ⟨N, hN⟩ := bip_cyclic_core.{u} K n hK hKe hn p ε hp hp1 hε hε'
  refine ⟨N, ?_⟩
  intro V _ _ G _ c m r δ ℓ U₁ η ρ ε₀ εP A A₀ B B₀ Acl Bcl J hpart hAB hP hAU hBU hNm hδA hδB hJ hJd
    hU hℓ hres hUr havail h2r hη0 hηδ hηε hPε he₀ hρ hρ8 hq hm hℓm
  -- basic facts
  have hAcl : ∀ i, Acl i ⊆ A := fun i v hv => by
    rw [← hAU]; exact mem_biUnion.2 ⟨i, mem_univ _, hv⟩
  have hBcl : ∀ i, Bcl i ⊆ B := fun i v hv => by
    rw [← hBU]; exact mem_biUnion.2 ⟨i, mem_univ _, hv⟩
  have hBnA : ∀ v ∈ B, v ∉ A := by
    intro v hv hvA
    have : v ∈ (A ∪ A₀)ᶜ := by rw [hpart.2.2]; exact mem_union_left _ hv
    exact (mem_compl.1 this) (mem_union_left _ hvA)
  have hB0nA : ∀ v ∈ B₀, v ∉ A := by
    intro v hv hvA
    have : v ∈ (A ∪ A₀)ᶜ := by rw [hpart.2.2]; exact mem_union_right _ hv
    exact (mem_compl.1 this) (mem_union_left _ hvA)
  have hA0nB : ∀ v ∈ A₀, v ∉ B := by
    intro v hv hvB
    have : v ∈ (A ∪ A₀)ᶜ := by rw [hpart.2.2]; exact mem_union_left _ hvB
    exact (mem_compl.1 this) (mem_union_right _ hv)
  have hAA := hP.disj_A
  have hBB := hP.disj_B
  have hABc := hP.disj_AB
  -- labels
  choose Lab hLab using fun s => exists_jLabel_of_bes hpart hAB (hJ s).1 (hJ s).2 hAcl hBcl
  -- vertices of `J s` in `A` lie in `A_{i₁} ∪ A_{i₂}`, in `B` in `B_{i₃} ∪ B_{i₄}`
  have hloc : ∀ s v, (∃ w, psAdj (J s) v w) →
      (v ∈ A → v ∈ Acl s.2.1.1 ∨ v ∈ Acl s.2.1.2.1) ∧
      (v ∈ B → v ∈ Bcl s.2.1.2.2.1 ∨ v ∈ Bcl s.2.1.2.2.2) := by
    intro s v ⟨w, q, hq, hvw⟩
    have hvq : v ∈ q := by
      rcases hvw with h | h
      · exact (mem_of_pair_infix h).1
      · exact (mem_of_pair_infix h).2
    have hsub := (hJ s).2.sub q hq v hvq
    simp only [mem_union] at hsub
    constructor
    · intro hvA
      rcases hsub with ((((h | h) | h) | h) | h) | h
      · exact absurd h (disjoint_left.1 hpart.1 hvA)
      · exact absurd hvA (hB0nA v h)
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hvA (hBnA v (hBcl _ h))
      · exact absurd hvA (hBnA v (hBcl _ h))
    · intro hvB
      rcases hsub with ((((h | h) | h) | h) | h) | h
      · exact absurd hvB (hA0nB v h)
      · exact absurd h (disjoint_left.1 hpart.2.1 hvB)
      · exact absurd (hAcl _ h) (hBnA v hvB)
      · exact absurd (hAcl _ h) (hBnA v hvB)
      · exact Or.inl h
      · exact Or.inr h
  -- the cluster-level data on `X = A ∪ B`
  have hjAB : ∀ s, ∀ e ∈ jstar (Lab s), e.1 ∈ A ∪ B ∧ e.2 ∈ A ∪ B := fun s e he =>
    ⟨mem_union_left _ ((hLab s).jstar_mem he).1, mem_union_right _ ((hLab s).jstar_mem he).2.1⟩
  have hmapF : ∀ s, (liftP (A ∪ B) (jstar (Lab s))).map (fun x => ((x.1 : V), (x.2 : V))) =
      jstar (Lab s) := fun s => map_liftP _ _ (hjAB s)
  obtain ⟨σ, T, a, hT1, hT2, hT3, hT4, hT5⟩ := hN (X := {v // v ∈ A ∪ B}) c m r δ ℓ U₁ η ρ
    (fun i => (Acl i).subtype (· ∈ A ∪ B)) (fun i => (Bcl i).subtype (· ∈ A ∪ B))
    (fun x y => G.Adj x.1 y.1) (fun s => liftP (A ∪ B) (jstar (Lab s))) hNm
    (fun i => by
      rw [card_subtype, filter_true_of_mem fun v hv => mem_union_left _ (hAcl i hv)]
      exact hP.card_A i)
    (fun i => by
      rw [card_subtype, filter_true_of_mem fun v hv => mem_union_right _ (hBcl i hv)]
      exact hP.card_B i)
    (fun i j hij => disjoint_left.2 fun x h h' =>
      disjoint_left.1 (hAA hij) (mem_subtype.1 h) (mem_subtype.1 h'))
    (fun i j hij => disjoint_left.2 fun x h h' =>
      disjoint_left.1 (hBB hij) (mem_subtype.1 h) (mem_subtype.1 h'))
    (fun i j => disjoint_left.2 fun x h h' =>
      disjoint_left.1 (hABc i j) (mem_subtype.1 h) (mem_subtype.1 h'))
    (fun x => by
      rcases mem_union.1 x.2 with h | h
      · have h' : (x : V) ∈ clusterUnion Acl := by rw [hAU]; exact h
        obtain ⟨i, -, hi⟩ := mem_biUnion.1 h'
        exact Or.inl ⟨i, mem_subtype.2 hi⟩
      · have h' : (x : V) ∈ clusterUnion Bcl := by rw [hBU]; exact h
        obtain ⟨i, -, hi⟩ := mem_biUnion.1 h'
        exact Or.inr ⟨i, mem_subtype.2 hi⟩)
    (fun x y h => h.symm)
    (fun a b x hx => by
      rw [card_subtype_filter _ _ (fun v hv => mem_union_right _ (hBcl b hv))]
      convert hδA a b x.1 (mem_subtype.1 hx) using 3)
    (fun a b y hy => by
      rw [card_subtype_filter _ _ (fun v hv => mem_union_left _ (hAcl a hv))
        (fun v => G.Adj v y.1)]
      convert hδB a b y.1 (mem_subtype.1 hy) using 3)
    (fun s => by
      have := jstar_nodup (hLab s).nodup
      rw [← hmapF s] at this
      exact this.of_map _)
    (fun s e he e' he' h => by
      have k := jstar_inj (hLab s).nodup _ (mem_liftP.1 he) _ (mem_liftP.1 he')
        (h.imp (congrArg Subtype.val) (congrArg Subtype.val))
      simp only [Prod.mk.injEq] at k
      exact Prod.ext (Subtype.ext k.1) (Subtype.ext k.2))
    (fun s e he => by
      have k := (hLab s).jstar_mem (mem_liftP.1 he)
      have k1 := (hloc s _ k.2.2.1).1 k.1
      have k2 := (hloc s _ k.2.2.2).2 k.2.1
      exact ⟨k1.imp (fun h => mem_subtype.2 h) (fun h => mem_subtype.2 h),
        k2.imp (fun h => mem_subtype.2 h) (fun h => mem_subtype.2 h)⟩)
    (fun s => by
      refine (List.length_filterMap_le _ _).trans ?_
      exact (hLab s).length_jstar_le.trans (hℓ s))
    (fun y => by
      refine le_trans (card_le_card fun s hs => ?_) (hU y.1 y.2)
      rw [mem_filter] at hs ⊢
      obtain ⟨e, he, rfl⟩ := hs.2
      exact ⟨mem_univ _, ((hLab s).jstar_mem (mem_liftP.1 he)).2.2.2⟩)
    hres hUr havail h2r hη0 hηδ hηε hPε he₀ hρ hρ8 hq hm hℓm
  -- the arcs of the cycles in `V`
  have hcrossV : ∀ s (x : {v // v ∈ A ∪ B}), (∀ e ∈ liftP (A ∪ B) (jstar (Lab s)), e.1 ≠ x) →
      ((∃ i, x.1 ∈ Acl i) ∧ ∃ i, (σ s x).1 ∈ Bcl i) ∨
        ((∃ i, x.1 ∈ Bcl i) ∧ ∃ i, (σ s x).1 ∈ Acl i) := by
    intro s x hx
    rcases (hT4 s x hx).2 with ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ | ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩
    · exact Or.inl ⟨⟨i, mem_subtype.1 hi⟩, ⟨i', mem_subtype.1 hi'⟩⟩
    · exact Or.inr ⟨⟨i, mem_subtype.1 hi⟩, ⟨i', mem_subtype.1 hi'⟩⟩
  have hout : ∀ s, ∃ D : List V, D.Nodup ∧ (∀ v, v ∈ D) ∧ CycChain G.Adj D ∧
      (∀ q ∈ J s, q <:+: D ∨ q.reverse <:+: D) ∧
      ∀ u v, CycAdj D u v →
        (∃ x : {v // v ∈ A ∪ B}, x.1 = u ∧ (σ s x).1 = v ∧
          ∀ e ∈ liftP (A ∪ B) (jstar (Lab s)), e.1 ≠ x) ∨
        (∃ x : {v // v ∈ A ∪ B}, x.1 = v ∧ (σ s x).1 = u ∧
          ∀ e ∈ liftP (A ∪ B) (jstar (Lab s)), e.1 ≠ x) ∨ psAdj (J s) u v := by
    intro s
    set σV : V → V := fun v => if h : v ∈ A ∪ B then (σ s ⟨v, h⟩).1 else v with hσVdef
    have hσV : ∀ x : {v // v ∈ A ∪ B}, σV x.1 = (σ s x).1 := by
      intro x; simp only [hσVdef, dif_pos x.2]
    have hσV' : ∀ v, v ∉ A ∪ B → σV v = v := fun v hv => by simp only [hσVdef, dif_neg hv]
    have hσinj : Function.Injective σV := by
      intro u w h
      by_cases hu : u ∈ A ∪ B <;> by_cases hw : w ∈ A ∪ B
      · have k : (σ s ⟨u, hu⟩).1 = (σ s ⟨w, hw⟩).1 := by
          rw [← hσV ⟨u, hu⟩, ← hσV ⟨w, hw⟩]; exact h
        have := (σ s).injective (Subtype.ext k)
        exact congrArg Subtype.val this
      · exfalso
        have k : (σ s ⟨u, hu⟩).1 = w := (hσV ⟨u, hu⟩).symm.trans (h.trans (hσV' w hw))
        exact hw (k ▸ (σ s ⟨u, hu⟩).2)
      · exfalso
        have k : (σ s ⟨w, hw⟩).1 = u := (hσV ⟨w, hw⟩).symm.trans (h.symm.trans (hσV' u hu))
        exact hu (k ▸ (σ s ⟨w, hw⟩).2)
      · exact (hσV' u hu).symm.trans (h.trans (hσV' w hw))
    set TV := (T s).map Subtype.val with hTVdef
    have hTVnd : TV.Nodup := (hT1 s).1.map Subtype.val_injective
    have hTVall : ∀ v, v ∈ TV ↔ v ∈ A ∪ B := by
      intro v
      rw [hTVdef, List.mem_map]
      exact ⟨fun ⟨x, _, hx⟩ => hx ▸ x.2, fun h => ⟨⟨v, h⟩, (hT1 s).2.1 _, rfl⟩⟩
    have hTVch : CycChain (fun u w => σV u = w) TV := by
      have := (hT1 s).2.2.1
      unfold CycChain at this ⊢
      rw [hTVdef, ← List.map_take, ← List.map_append, List.isChain_map]
      exact this.imp fun x y h => by rw [hσV, h]
    -- a non-fictive arc of `σV`
    have harc : ∀ u v, σV u = v → u ∈ A ∪ B → (∀ e ∈ jstar (Lab s), e.1 ≠ u) →
        G.Adj u v ∧ ∃ x : {v // v ∈ A ∪ B}, x.1 = u ∧ (σ s x).1 = v ∧
          ∀ e ∈ liftP (A ∪ B) (jstar (Lab s)), e.1 ≠ x := by
      intro u v h hu hne
      have hx : ∀ e ∈ liftP (A ∪ B) (jstar (Lab s)), e.1 ≠ ⟨u, hu⟩ := by
        intro e he h'
        exact hne _ (mem_liftP.1 he) (by rw [h'])
      have k := (hT4 s ⟨u, hu⟩ hx).1
      rw [← hσV ⟨u, hu⟩] at k
      simp only at k
      rw [h] at k
      refine ⟨k, ⟨u, hu⟩, rfl, ?_, hx⟩
      rw [← hσV ⟨u, hu⟩]; exact h
    by_cases hnil : jstar (Lab s) = []
    · -- `J s = ∅` and `V₀ = ∅`
      have hJe : ∀ q, q ∉ J s := fun q hq => jstar_ne_nil (hLab s) hq hnil
      have hall : ∀ v, v ∈ A ∪ B := by
        intro v
        by_cases h0 : v ∈ A₀ ∪ B₀
        · obtain ⟨q, hq, -⟩ := (hJ s).2.cover v h0
          exact absurd hq (hJe q)
        · by_cases hA' : v ∈ A ∪ A₀
          · rcases mem_union.1 hA' with h | h
            · exact mem_union_left _ h
            · exact absurd (mem_union_left _ h) h0
          · have : v ∈ B ∪ B₀ := by rw [← hpart.2.2]; exact mem_compl.2 hA'
            rcases mem_union.1 this with h | h
            · exact mem_union_right _ h
            · exact absurd (mem_union_right _ h) h0
      have hnt : ∀ u, ∀ e ∈ jstar (Lab s), e.1 ≠ u := by
        intro u e he; rw [hnil] at he; simp at he
      refine ⟨TV, hTVnd, fun v => (hTVall v).2 (hall v), ?_, fun q hq => absurd hq (hJe q), ?_⟩
      · unfold CycChain at hTVch ⊢
        exact hTVch.imp fun u w h => (harc u w h (hall u) (hnt u)).1
      · intro u v huv
        have hsym : CycChain (fun u w => σV u = w ∨ σV w = u) TV := by
          unfold CycChain at hTVch ⊢
          exact hTVch.imp fun u w h => Or.inl h
        rcases hsym.cycAdj_le (fun u w h => h.symm) huv with h | h
        · exact Or.inl (harc u v h (hall u) (hnt u)).2
        · exact Or.inr (Or.inl (harc v u h (hall v) (hnt v)).2)
    · -- the triples `x_r → y_r → a_r`
      set aV : V → V := fun v => if h : v ∈ A ∪ B then (a s ⟨v, h⟩).1 else v with haVdef
      set tr : List (V × V × V) := (jstar (Lab s)).map fun e => (e.1, e.2, aV e.2) with htrdef
      have hmemF : ∀ e (he : e ∈ jstar (Lab s)), ((⟨e.1, (hjAB s e he).1⟩ : {v // v ∈ A ∪ B}),
          (⟨e.2, (hjAB s e he).2⟩ : {v // v ∈ A ∪ B})) ∈ liftP (A ∪ B) (jstar (Lab s)) :=
        fun e he => mem_liftP.2 he
      have haV : ∀ e (he : e ∈ jstar (Lab s)), aV e.2 = (a s ⟨e.2, (hjAB s e he).2⟩).1 := by
        intro e he; simp only [haVdef, dif_pos (hjAB s e he).2]
      have htr_ne : tr ≠ [] := by
        rw [htrdef]; exact fun h => hnil (List.map_eq_nil_iff.1 h)
      have hσt : ∀ t ∈ tr, σV t.1 = t.2.1 ∧ σV t.2.1 = t.2.2 := by
        intro t ht
        rw [htrdef, List.mem_map] at ht
        obtain ⟨e, he, rfl⟩ := ht
        have k := hT2 s _ (hmemF e he)
        refine ⟨?_, ?_⟩
        · show σV e.1 = e.2
          have := hσV ⟨e.1, (hjAB s e he).1⟩
          simp only at this
          rw [this, k.1]
        · show σV e.2 = aV e.2
          have := hσV ⟨e.2, (hjAB s e he).2⟩
          simp only at this
          rw [this, haV e he, k.2.1]
      have hd : TripDistinct tr := by
        refine ⟨?_, ?_⟩
        · rw [htrdef]
          refine List.Nodup.map_on (fun e he e' he' h => ?_) (jstar_nodup (hLab s).nodup)
          simp only [Prod.mk.injEq] at h
          exact jstar_inj (hLab s).nodup e he e' he' (Or.inl h.1)
        · intro t ht t' ht'
          rw [htrdef, List.mem_map] at ht ht'
          obtain ⟨e, he, rfl⟩ := ht
          obtain ⟨e', he', rfl⟩ := ht'
          have ke := (hLab s).jstar_mem he
          have ke' := (hLab s).jstar_mem he'
          have k := hT2 s _ (hmemF e he)
          have k' := hT2 s _ (hmemF e' he')
          obtain ⟨i', hi'⟩ := k'.2.2.1
          have haA : aV e'.2 ∈ A := by rw [haV e' he']; exact hAcl i' (mem_subtype.1 hi')
          refine ⟨fun h => ?_, ?_, ?_, ?_⟩
          · simp only at h
            rw [haV e he, haV e' he'] at h
            have := hT3 s _ (hmemF e he) _ (hmemF e' he') (Subtype.ext h)
            simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
            have : e = e' := Prod.ext this.1 this.2
            rw [this]
          · simp only
            intro h
            have := k'.2.2.2 _ (hmemF e he)
            apply this
            apply Subtype.ext
            rw [← haV e' he']
            exact h.symm
          · simp only
            intro h
            exact hBnA _ ke.2.1 (h ▸ haA)
          · simp only
            intro h
            exact hBnA _ ke.2.1 (h ▸ ke'.1)
      have hmemT : ∀ t ∈ tr, t.1 ∈ TV ∧ t.2.1 ∈ TV := by
        intro t ht
        rw [htrdef, List.mem_map] at ht
        obtain ⟨e, he, rfl⟩ := ht
        exact ⟨(hTVall _).2 (hjAB s e he).1, (hTVall _).2 (hjAB s e he).2⟩
      have hsub : (tr.map (·.2.2)).Sublist TV := by
        have k := (hT1 s).2.2.2
        have e1 : tr.map (·.2.2) = ((liftP (A ∪ B) (jstar (Lab s))).map
            fun e => a s e.2).map Subtype.val := by
          rw [htrdef, List.map_map]
          conv_lhs => rw [← hmapF s]
          rw [List.map_map, List.map_map]
          refine List.map_congr_left fun x hx => ?_
          simp only [Function.comp_apply, haVdef, dif_pos x.2.2]
        rw [e1, hTVdef]
        exact k.map _
      obtain ⟨Sg, hS1, hS2, hS3, hS4⟩ :=
        exists_consistent_segs hσinj hTVnd hTVch htr_ne hd hσt hmemT hsub
      have hS1' : Sg.map Seg.pair = jstar (Lab s) := by
        rw [hS1, htrdef, List.map_map]
        exact List.map_id'' (fun e => rfl) _
      have hnf : ∀ u v, nfPair Sg u v → G.Adj u v ∧ ∃ x : {v // v ∈ A ∪ B}, x.1 = u ∧
          (σ s x).1 = v ∧ ∀ e ∈ liftP (A ∪ B) (jstar (Lab s)), e.1 ≠ x := by
        intro u v h
        obtain ⟨h1, h2⟩ := hS4 u v h
        have hu : u ∈ A ∪ B := (hTVall u).1 ((hS3 u).1 (nfPair_mem h).1)
        refine harc u v h1 hu fun e he h' => h2 ?_
        rw [htrdef, List.map_map, List.mem_map]
        exact ⟨e, he, h'⟩
      have hDV : ∀ v, v ∈ segL Sg ↔ v ∈ A ∪ B := fun v => (hS3 v).trans (hTVall v)
      obtain ⟨D', hD1, hD2, hD3, hD4, hD5⟩ := prop_5_5_1 hpart (hJ s).1 (hJ s).2 hAcl hBcl
        (hLab s) hS1' hS2 hDV
        (fun g hg => chain_of_pairs fun u v huv => (hnf u v (Or.inl ⟨g, hg, huv⟩)).1)
        (by
          unfold CycChain
          exact chain_of_pairs fun g g' hgg => (hnf _ _ (Or.inr ⟨g, g', hgg, rfl, rfl⟩)).1)
      refine ⟨D', hD1, hD2, hD3, hD5, ?_⟩
      intro u v huv
      have := hD4.cycAdj_le (fun u v h => by
        rcases h with ⟨hg, hn | hn⟩ | hp
        · exact Or.inl ⟨hg.symm, Or.inr hn⟩
        · exact Or.inl ⟨hg.symm, Or.inl hn⟩
        · exact Or.inr hp.symm) huv
      rcases this with ⟨-, hn | hn⟩ | hp
      · exact Or.inl (hnf u v hn).2
      · exact Or.inr (Or.inl (hnf v u hn).2)
      · exact Or.inr (Or.inr hp)
  choose D hD1 hD2 hD3 hD4 hD5 using hout
  -- `J`-edges stay inside `A'` or `B'`
  have hsame : ∀ s u v, psAdj (J s) u v → u ∈ A ∪ B → v ∈ A ∪ B →
      ((∃ i, u ∈ Acl i) ∧ ∃ i, v ∈ Acl i) ∨ ((∃ i, u ∈ Bcl i) ∧ ∃ i, v ∈ Bcl i) := by
    intro s u v h hu hv
    rcases (hJ s).2.edgesAB u v h hu hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    · exact Or.inl ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    · exact Or.inr ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    · exact Or.inr ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  have hAxB : ∀ v i j, v ∈ Acl i → v ∈ Bcl j → False :=
    fun v i j h h' => disjoint_left.1 (hABc i j) h h'
  -- an arc and a `J`-edge are different
  have harcJ : ∀ s s' (x : {v // v ∈ A ∪ B}), (∀ e ∈ liftP (A ∪ B) (jstar (Lab s)), e.1 ≠ x) →
      ¬ psAdj (J s') x.1 (σ s x).1 := by
    intro s s' x hx hp
    rcases hsame s' _ _ hp x.2 (σ s x).2 with ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ | ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ <;>
      rcases hcrossV s x hx with ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ | ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩
    · exact hAxB _ _ _ hi' hk'
    · exact hAxB _ _ _ hi hk
    · exact hAxB _ _ _ hk hi
    · exact hAxB _ _ _ hk' hi'
  refine ⟨D, fun s => ⟨hD1 s, hD2 s, hD3 s, hD4 s⟩, ?_⟩
  intro s s' hss u v h h'
  rcases hD5 s u v h with ⟨x, rfl, hx2, hx3⟩ | ⟨x, rfl, hx2, hx3⟩ | k <;>
    rcases hD5 s' _ _ h' with ⟨x', hx1', hx2', hx3'⟩ | ⟨x', hx1', hx2', hx3'⟩ | k'
  · obtain rfl := Subtype.ext hx1'
    exact (hT5 s s' _ _ hss hx3 hx3').1 ⟨rfl, Subtype.ext (hx2'.trans hx2.symm)⟩
  · have e1 : x' = σ s x := Subtype.ext (hx1'.trans hx2.symm)
    exact (hT5 s s' x x' hss hx3 hx3').2 ⟨e1, Subtype.ext hx2'⟩
  · exact harcJ s s' x hx3 (by rw [hx2]; exact k')
  · have e1 : x' = σ s x := Subtype.ext (hx1'.trans hx2.symm)
    exact (hT5 s s' x x' hss hx3 hx3').2 ⟨e1, Subtype.ext hx2'⟩
  · obtain rfl := Subtype.ext hx1'
    exact (hT5 s s' _ _ hss hx3 hx3').1 ⟨rfl, Subtype.ext (hx2'.trans hx2.symm)⟩
  · exact harcJ s s' x hx3 (by rw [hx2]; exact k'.symm)
  · exact harcJ s' s x' hx3' (by rw [hx1', hx2']; exact k)
  · exact harcJ s' s x' hx3' (by rw [hx1', hx2']; exact k.symm)
  · exact hJd s s' hss u v k k'

end CKLOT
