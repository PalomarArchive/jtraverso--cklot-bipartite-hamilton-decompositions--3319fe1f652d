/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipStarLabel

/-!
# `J*` for a balanced exceptional system; Propositions 4.4.1 (ii) and 5.5.1

* `exists_jLabel`: an `A₀B₀`-path system whose `A`- and `B`-endpoints are equinumerous has a
  labelling (the memoir's `x₁x₂, …, y_{2s-1}y_{2s}, x_{2s+1}y_{2s+1}, …`): the numbers of `AA`- and
  `BB`-paths agree, couples are formed by zipping them, and `AB`-paths are oriented from `A`.
* `exists_jLabel_of_bes`: the same for a balanced exceptional system (via (BES3) and Prop 4.2.5).
* `prop_4_4_1_ii_bes` / `prop_5_5_1`: if `J ⊆ G` is a BES and `D` is a (directed) Hamilton cycle on
  `A ∪ B` consistent with `J*` (presented as `segL S`) whose non-fictive pairs are edges of `G`,
  then `D − J* + J` is a Hamilton cycle of `G` containing `J`, whose edges are edges of
  `D − J*` or of `J`.
-/

@[expose] public section

namespace CKLOT

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-! ### Generic list helpers -/

theorem exists_map_eq {α β γ : Type*} {f : β → γ} {g : α → γ} {Q : β → Prop} :
    ∀ l : List α, (∀ x ∈ l, ∃ y, f y = g x ∧ Q y) →
      ∃ m : List β, m.map f = l.map g ∧ ∀ y ∈ m, Q y
  | [], _ => ⟨[], rfl, by simp⟩
  | a :: l, h => by
    obtain ⟨y, hy, hQ⟩ := h a (by simp)
    obtain ⟨m, hm, hm'⟩ := exists_map_eq l fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨y :: m, by simp [hy, hm], fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hQ
    · exact hm' z hz

theorem exists_split_path {p : List V} (hp : 2 ≤ p.length) : ∃ a I b, p = a :: (I ++ [b]) := by
  cases p with
  | nil => simp at hp
  | cons a t =>
    have ht : t ≠ [] := by rintro rfl; simp at hp
    exact ⟨a, t.dropLast, t.getLast ht, by rw [List.dropLast_append_getLast ht]⟩

theorem tail_dropLast_split (a b : V) (I : List V) : (a :: (I ++ [b])).tail.dropLast = I := by
  simp

theorem reverse_split (a b : V) (I : List V) :
    (a :: (I ++ [b])).reverse = b :: (I.reverse ++ [a]) := by
  simp

/-- The first vertex of `p` lies in `S`. -/
def startsIn (S : Finset V) (p : List V) : Prop := ∃ a ∈ p.head?, a ∈ S

/-- The last vertex of `p` lies in `S`. -/
def endsIn (S : Finset V) (p : List V) : Prop := ∃ a ∈ p.getLast?, a ∈ S

instance (S : Finset V) : DecidablePred (startsIn S) := fun p =>
  inferInstanceAs (Decidable (∃ a ∈ p.head?, a ∈ S))
instance (S : Finset V) : DecidablePred (endsIn S) := fun p =>
  inferInstanceAs (Decidable (∃ a ∈ p.getLast?, a ∈ S))

theorem startsIn_split (S : Finset V) (a b : V) (I : List V) :
    startsIn S (a :: (I ++ [b])) ↔ a ∈ S := by
  constructor
  · rintro ⟨x, hx, hxS⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    exact hx ▸ hxS
  · intro h; exact ⟨a, Option.mem_def.2 rfl, h⟩

theorem endsIn_split (S : Finset V) (a b : V) (I : List V) :
    endsIn S (a :: (I ++ [b])) ↔ b ∈ S := by
  constructor
  · rintro ⟨x, hx, hxS⟩
    rw [getLast?_cons_append_single, Option.mem_def, Option.some.injEq] at hx
    exact hx ▸ hxS
  · intro h; exact ⟨b, by rw [getLast?_cons_append_single]; exact Option.mem_def.2 rfl, h⟩

/-- Orientation of a path: unchanged if it starts in `A`, reversed otherwise. -/
def orientA (A : Finset V) (p : List V) : List V := if startsIn A p then p else p.reverse

theorem mem_orientA {A : Finset V} {p : List V} {v : V} : v ∈ orientA A p ↔ v ∈ p := by
  unfold orientA; split_ifs <;> simp

/-! ### Existence of a labelling -/

/-- **Labelling of an `A₀B₀`-path system** with equally many `A`- and `B`-endpoints. -/
theorem exists_jLabel [Fintype V] {R : V → V → Prop} {A A₀ B B₀ : Finset V}
    {J : Finset (List V)} (hpart : IsPart4 A A₀ B B₀) (hP : IsPathSys R J)
    (hQ : IsA0B0Sys A A₀ B B₀ J)
    (hcnt : #(A.filter fun v => ∃ p ∈ J, v ∈ p) = #(B.filter fun v => ∃ p ∈ J, v ∈ p)) :
    ∃ L, IsJLabel A B J L := by
  have hAB : ∀ v, v ∈ A → v ∉ B := fun v hA hB =>
    disjoint_left.1 hpart.disjoint_AB (mem_union_left _ hA) (mem_union_left _ hB)
  have hsplit : ∀ p ∈ J, ∃ a I b, p = a :: (I ++ [b]) ∧ a ∈ A ∪ B ∧ b ∈ A ∪ B := by
    intro p hp
    obtain ⟨a, I, b, rfl⟩ := exists_split_path (hP.len p hp)
    refine ⟨a, I, b, rfl, hQ.head_mem _ hp a (Option.mem_def.2 rfl), hQ.last_mem _ hp b ?_⟩
    rw [getLast?_cons_append_single]; exact Option.mem_def.2 rfl
  -- endpoint counts
  have hdA : Disjoint A (A₀ ∪ B₀) := by
    rw [disjoint_union_right]
    exact ⟨hpart.1, disjoint_of_subset_left subset_union_left
      (disjoint_of_subset_right subset_union_right hpart.disjoint_AB)⟩
  have hdB : Disjoint B (A₀ ∪ B₀) := by
    rw [disjoint_union_right]
    exact ⟨disjoint_of_subset_left subset_union_left
      (disjoint_of_subset_right subset_union_right hpart.disjoint_AB.symm), hpart.2.1⟩
  have hin : ∀ S : Finset V, Disjoint S (A₀ ∪ B₀) → ∀ p ∈ J, ∀ v ∈ p.tail.dropLast, v ∉ S :=
    fun S hS p hp v hv hvS => disjoint_left.1 hS hvS (hQ.inner p hp v hv)
  have cA : #(A.filter fun v => ∃ p ∈ J, v ∈ p) = #(J.filter (startsIn A)) + #(J.filter (endsIn A)) :=
    card_filter_mem_paths hP (hin A hdA)
  have cB : #(B.filter fun v => ∃ p ∈ J, v ∈ p) = #(J.filter (startsIn B)) + #(J.filter (endsIn B)) :=
    card_filter_mem_paths hP (hin B hdB)
  have hhB : J.filter (startsIn B) = J.filter (fun p => ¬ startsIn A p) := by
    refine filter_congr fun p hp => ?_
    obtain ⟨a, I, b, rfl, ha, _⟩ := hsplit p hp
    rw [startsIn_split, startsIn_split]
    constructor
    · exact fun h h' => hAB a h' h
    · intro h; rcases mem_union.1 ha with h' | h'
      · exact absurd h' h
      · exact h'
  have hlB : J.filter (endsIn B) = J.filter (fun p => ¬ endsIn A p) := by
    refine filter_congr fun p hp => ?_
    obtain ⟨a, I, b, rfl, _, hb⟩ := hsplit p hp
    rw [endsIn_split, endsIn_split]
    constructor
    · exact fun h h' => hAB b h' h
    · intro h; rcases mem_union.1 hb with h' | h'
      · exact absurd h' h
      · exact h'
  have tH := card_filter_add_card_filter_not (s := J) (startsIn A)
  have tL := card_filter_add_card_filter_not (s := J) (endsIn A)
  rw [hhB, hlB] at cB
  have hsum : #(J.filter (startsIn A)) + #(J.filter (endsIn A)) = #J := by omega
  -- `#AA = #BB`
  have hcardAB : #(J.filter fun p => startsIn A p ∧ endsIn A p) =
      #(J.filter fun p => ¬ startsIn A p ∧ ¬ endsIn A p) := by
    have e1 := card_union_add_card_inter (J.filter (startsIn A)) (J.filter (endsIn A))
    rw [← filter_or, ← filter_and] at e1
    have e2 := card_filter_add_card_filter_not (s := J) (fun p => startsIn A p ∨ endsIn A p)
    have e3 : J.filter (fun p => ¬ (startsIn A p ∨ endsIn A p)) =
        J.filter (fun p => ¬ startsIn A p ∧ ¬ endsIn A p) := filter_congr fun p _ => not_or
    rw [e3] at e2
    omega
  -- the lists
  obtain ⟨lAA, hlAA⟩ : ∃ l, l = (J.filter fun p => startsIn A p ∧ endsIn A p).toList := ⟨_, rfl⟩
  obtain ⟨lBB, hlBB⟩ : ∃ l, l = (J.filter fun p => ¬ startsIn A p ∧ ¬ endsIn A p).toList :=
    ⟨_, rfl⟩
  obtain ⟨lmx, hlmx⟩ : ∃ l, l = (J.filter fun p => ¬ (startsIn A p ∧ endsIn A p) ∧
      ¬ (¬ startsIn A p ∧ ¬ endsIn A p)).toList := ⟨_, rfl⟩
  have hlen : lAA.length = lBB.length := by rw [hlAA, hlBB, length_toList, length_toList, hcardAB]
  have mAA' : ∀ p, p ∈ lAA ↔ p ∈ J ∧ startsIn A p ∧ endsIn A p := fun p => by
    rw [hlAA, mem_toList, mem_filter]
  have mBB' : ∀ p, p ∈ lBB ↔ p ∈ J ∧ ¬ startsIn A p ∧ ¬ endsIn A p := fun p => by
    rw [hlBB, mem_toList, mem_filter]
  have mmx' : ∀ p, p ∈ lmx ↔ p ∈ J ∧ ¬ (startsIn A p ∧ endsIn A p) ∧
      ¬ (¬ startsIn A p ∧ ¬ endsIn A p) := fun p => by
    rw [hlmx, mem_toList, mem_filter]
  have mAA := fun p => (mAA' p).1
  have mBB := fun p => (mBB' p).1
  have mmx := fun p => (mmx' p).1
  have ndAA : lAA.Nodup := hlAA ▸ nodup_toList _
  have ndBB : lBB.Nodup := hlBB ▸ nodup_toList _
  have ndmx : lmx.Nodup := hlmx ▸ nodup_toList _
  -- couples
  obtain ⟨Lc, hLc, hLc'⟩ := exists_map_eq (f := JSkel.paths)
    (g := fun pq : List V × List V => [orientA A pq.1, orientA A pq.2])
    (Q := fun s => s.Ends A B) (lAA.zip lBB) (by
      rintro ⟨p, q⟩ hpq
      obtain ⟨hp, hq⟩ := List.of_mem_zip hpq
      obtain ⟨hpJ, hp1, hp2⟩ := mAA p hp
      obtain ⟨hqJ, hq1, hq2⟩ := mBB q hq
      obtain ⟨a, I, b, rfl, ha, hb⟩ := hsplit p hpJ
      obtain ⟨c, I', d, rfl, hc, hd⟩ := hsplit q hqJ
      rw [startsIn_split] at hp1 hq1
      rw [endsIn_split] at hp2 hq2
      refine ⟨.couple a b d c I I'.reverse, ?_, ?_⟩
      · simp only [JSkel.paths, orientA, startsIn_split, if_pos hp1, if_neg hq1, reverse_split]
      · refine ⟨hp1, hp2, ?_, ?_⟩
        · rcases mem_union.1 hd with h | h
          · exact absurd h hq2
          · exact h
        · rcases mem_union.1 hc with h | h
          · exact absurd h hq1
          · exact h)
  -- singles
  obtain ⟨Lm, hLm, hLm'⟩ := exists_map_eq (f := JSkel.paths)
    (g := fun p : List V => [orientA A p]) (Q := fun s => s.Ends A B) lmx (by
      intro p hp
      obtain ⟨hpJ, h1, h2⟩ := mmx p hp
      obtain ⟨a, I, b, rfl, ha, hb⟩ := hsplit p hpJ
      rw [startsIn_split, endsIn_split] at h1 h2
      by_cases haA : a ∈ A
      · have hbA : b ∉ A := fun hbA => h1 ⟨haA, hbA⟩
        refine ⟨.single a b I, ?_, haA, ?_⟩
        · simp only [JSkel.paths, orientA, startsIn_split, if_pos haA]
        · rcases mem_union.1 hb with h | h
          · exact absurd h hbA
          · exact h
      · have hbA : b ∈ A := by
          by_contra hbA; exact h2 ⟨haA, hbA⟩
        refine ⟨.single b a I.reverse, ?_, hbA, ?_⟩
        · simp only [JSkel.paths, orientA, startsIn_split, if_neg haA, reverse_split]
        · rcases mem_union.1 ha with h | h
          · exact absurd h haA
          · exact h)
  have hpaths : (Lc ++ Lm).map JSkel.paths =
      (lAA.zip lBB).map (fun pq => [orientA A pq.1, orientA A pq.2]) ++ lmx.map (fun p => [orientA A p]) := by
    rw [List.map_append, hLc, hLm]
  have hfst : (lAA.zip lBB).map Prod.fst = lAA := List.map_fst_zip hlen.le
  have hsnd : (lAA.zip lBB).map Prod.snd = lBB := List.map_snd_zip hlen.ge
  have orient_cases : ∀ p, orientA A p = p ∨ orientA A p = p.reverse := fun p => by
    unfold orientA; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨Lc ++ Lm, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · exact hLc' s hs
    · exact hLm' s hs
  · -- nodup
    have e0 : vertsL (Lc ++ Lm) =
        (((Lc ++ Lm).map JSkel.paths).map List.flatten).flatten := by
      simp only [vertsL, List.map_map]; rfl
    have e1 : (lAA.zip lBB).map (List.flatten ∘
        fun pq : List V × List V => [orientA A pq.1, orientA A pq.2]) =
        (lAA.zip lBB).map (fun pq => orientA A pq.1 ++ orientA A pq.2) :=
      List.map_congr_left fun pq _ => by simp
    have e2 : lmx.map (List.flatten ∘ fun p : List V => [orientA A p]) = lmx.map (orientA A) :=
      List.map_congr_left fun p _ => by simp
    rw [e0, hpaths, List.map_append, List.map_map, List.map_map, e1, e2, List.flatten_append]
    have hp1 := perm_flatten_map (orientA A ∘ Prod.fst)
      (fun pq : List V × List V => orientA A pq.1 ++ orientA A pq.2) (orientA A ∘ Prod.snd)
      (fun _ => List.Perm.refl _) (lAA.zip lBB)
    rw [← List.map_map, ← List.map_map, hfst, hsnd] at hp1
    refine ((hp1.append_right _).nodup_iff).2 ?_
    rw [← List.flatten_append, ← List.flatten_append, ← List.map_append, ← List.map_append]
    rw [List.nodup_flatten]
    have hmemJ : ∀ p ∈ lAA ++ lBB ++ lmx, p ∈ J := by
      intro p hp
      simp only [List.mem_append] at hp
      rcases hp with (hp | hp) | hp
      · exact (mAA p hp).1
      · exact (mBB p hp).1
      · exact (mmx p hp).1
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
      rcases orient_cases p with h | h <;> rw [h]
      · exact hP.nodup p (hmemJ p hp)
      · exact List.nodup_reverse.2 (hP.nodup p (hmemJ p hp))
    · rw [List.pairwise_map]
      have hnd : (lAA ++ lBB ++ lmx).Nodup := by
        rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨ndAA, ndBB, ?_⟩, ndmx, ?_⟩
        · intro a ha b hb hab
          subst hab
          exact (mBB a hb).2.1 (mAA a ha).2.1
        · intro a ha b hb hab
          subst hab
          obtain ⟨_, h1, h2⟩ := mmx a hb
          rcases List.mem_append.1 ha with ha | ha
          · exact h1 (mAA a ha).2
          · exact h2 (mBB a ha).2
      refine List.Pairwise.imp_of_mem (fun {p q} hp hq hpq => ?_) hnd
      intro v hv hv'
      rw [mem_orientA] at hv hv'
      exact hP.disj p (hmemJ p hp) q (hmemJ q hq) hpq v hv hv'
  · -- every path of `J` is labelled
    intro p hp
    have hmem : ∀ l ∈ (lAA.zip lBB).map (fun pq => [orientA A pq.1, orientA A pq.2]) ++
        lmx.map (fun p => [orientA A p]), ∃ s ∈ Lc ++ Lm, s.paths = l := by
      intro l hl
      rw [← hpaths] at hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl
      exact ⟨s, hs, rfl⟩
    have key : ∀ l ∈ (lAA.zip lBB).map (fun pq => [orientA A pq.1, orientA A pq.2]) ++
        lmx.map (fun p => [orientA A p]), orientA A p ∈ l →
        ∃ s ∈ Lc ++ Lm, ∃ q ∈ s.paths, p = q ∨ p = q.reverse := by
      intro l hl hpl
      obtain ⟨s, hs, hsl⟩ := hmem l hl
      refine ⟨s, hs, orientA A p, hsl ▸ hpl, ?_⟩
      rcases orient_cases p with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr (List.reverse_reverse p).symm
    by_cases hAA : startsIn A p ∧ endsIn A p
    · have hpl : p ∈ lAA := (mAA' p).2 ⟨hp, hAA⟩
      rw [← hfst] at hpl
      obtain ⟨pq, hpq, rfl⟩ := List.mem_map.1 hpl
      exact key _ (List.mem_append_left _ (List.mem_map_of_mem hpq)) (by simp)
    · by_cases hBB : ¬ startsIn A p ∧ ¬ endsIn A p
      · have hpl : p ∈ lBB := (mBB' p).2 ⟨hp, hBB⟩
        rw [← hsnd] at hpl
        obtain ⟨pq, hpq, rfl⟩ := List.mem_map.1 hpl
        exact key _ (List.mem_append_left _ (List.mem_map_of_mem hpq)) (by simp)
      · have hpl : p ∈ lmx := (mmx' p).2 ⟨hp, hAA, hBB⟩
        exact key _ (List.mem_append_right _ (List.mem_map_of_mem hpl)) (by simp)
  · -- every labelled path is a path of `J` (up to reversal)
    intro s hs q hq
    have hl : s.paths ∈ (Lc ++ Lm).map JSkel.paths := List.mem_map_of_mem hs
    rw [hpaths] at hl
    have hcase : ∀ p ∈ J, q = orientA A p → q ∈ J ∨ q.reverse ∈ J := by
      intro p hpJ hqp
      rcases orient_cases p with h | h <;> rw [h] at hqp <;> subst hqp
      · exact Or.inl hpJ
      · exact Or.inr (by rwa [List.reverse_reverse])
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨⟨p, p'⟩, hpq, he⟩ := List.mem_map.1 hl
      obtain ⟨hp, hp'⟩ := List.of_mem_zip hpq
      rw [← he] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with hq | hq
      · exact hcase p (mAA p hp).1 hq
      · exact hcase p' (mBB p' hp').1 hq
    · obtain ⟨p, hp, he⟩ := List.mem_map.1 hl
      rw [← he] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      exact hcase p (mmx p hp).1 hq

/-! ### Balanced exceptional systems -/

theorem isA0B0Sys_of_bes [Fintype V] {G : SimpleGraph V} {A A₀ B B₀ : Finset V} {K : ℕ}
    {Acl Bcl : Fin K → Finset V} {i₁ i₂ i₃ i₄ : Fin K} {ε₀ : ℝ} {J : Finset (List V)}
    (hP : IsPathSys G.Adj J) (hJ : IsBES A A₀ B B₀ Acl Bcl i₁ i₂ i₃ i₄ ε₀ J)
    (hAcl : ∀ i, Acl i ⊆ A) (hBcl : ∀ i, Bcl i ⊆ B) : IsA0B0Sys A A₀ B B₀ J := by
  have key : ∀ p ∈ J, ∀ a ∈ p, (∀ q ∈ J, a ∉ q.tail.dropLast) → a ∈ A ∪ B := by
    intro p hp a ha hno
    have h := hJ.sub p hp a ha
    simp only [mem_union] at h
    rcases h with ((((h | h) | h) | h) | h) | h
    · obtain ⟨q, hq, hq'⟩ := hJ.cover a (mem_union_left _ h); exact absurd hq' (hno q hq)
    · obtain ⟨q, hq, hq'⟩ := hJ.cover a (mem_union_right _ h); exact absurd hq' (hno q hq)
    · exact mem_union_left _ (hAcl _ h)
    · exact mem_union_left _ (hAcl _ h)
    · exact mem_union_right _ (hBcl _ h)
    · exact mem_union_right _ (hBcl _ h)
  refine ⟨fun p hp a ha => key p hp a (List.mem_of_mem_head? ha) (head_not_inner hP hp ha),
    fun p hp a ha => key p hp a (List.mem_of_mem_getLast? ha) (last_not_inner hP hp ha),
    hJ.inner, fun v hv => ?_⟩
  obtain ⟨p, hp, hv'⟩ := hJ.cover v hv
  exact ⟨p, hp, List.mem_of_mem_tail (List.dropLast_subset _ hv')⟩

/-- A balanced exceptional system has a labelling (the memoir's choice of `x₁, …, y_{s'}`). -/
theorem exists_jLabel_of_bes [Fintype V] {G : SimpleGraph V} {A A₀ B B₀ : Finset V} {K : ℕ}
    {Acl Bcl : Fin K → Finset V} {i₁ i₂ i₃ i₄ : Fin K} {ε₀ : ℝ} {J : Finset (List V)}
    (hpart : IsPart4 A A₀ B B₀) (hAB : #A = #B)
    (hP : IsPathSys G.Adj J) (hJ : IsBES A A₀ B B₀ Acl Bcl i₁ i₂ i₃ i₄ ε₀ J)
    (hAcl : ∀ i, Acl i ⊆ A) (hBcl : ∀ i, Bcl i ⊆ B) : ∃ L, IsJLabel A B J L := by
  have hQ := isA0B0Sys_of_bes hP hJ hAcl hBcl
  exact exists_jLabel hpart hP hQ ((isBalanced_psGraph_iff hpart hP hQ hAB).1 hJ.bal)

/-- The endpoints of the paths of a skeleton. -/
def JSkel.endsL : JSkel V → List V
  | couple x x' y y' _ _ => [x, x', y, y']
  | single x y _ => [x, y]

theorem JSkel.perm_paths (s : JSkel V) : s.paths.flatten.Perm (s.inner ++ s.endsL) := by
  cases s with
  | couple x x' y y' IA IB =>
    rw [List.perm_iff_count]
    intro a
    simp only [JSkel.paths, JSkel.inner, JSkel.endsL, List.flatten_cons, List.flatten_nil,
      List.count_append, List.count_cons, List.count_nil, List.append_nil]
    split_ifs <;> omega
  | single x y I =>
    rw [List.perm_iff_count]
    intro a
    simp only [JSkel.paths, JSkel.inner, JSkel.endsL, List.flatten_cons, List.flatten_nil,
      List.count_append, List.count_cons, List.count_nil, List.append_nil]
    split_ifs <;> omega

theorem IsJLabel.nodup_innerL {A B : Finset V} {J : Finset (List V)} {L : List (JSkel V)}
    (hL : IsJLabel A B J L) : (innerL L).Nodup := by
  have h := perm_flatten_map JSkel.inner (fun s => s.paths.flatten) JSkel.endsL
    JSkel.perm_paths L
  exact (List.nodup_append.1 (h.nodup_iff.1 hL.nodup)).1

/-- The paths of a skeleton have the form `x I y` with `I` inside the skeleton's interior. -/
theorem JSkel.paths_split (s : JSkel V) :
    ∀ q ∈ s.paths, ∃ a I b, q = a :: (I ++ [b]) ∧ ∀ v ∈ I, v ∈ s.inner := by
  cases s with
  | couple x x' y y' IA IB =>
    intro q hq
    simp only [JSkel.paths, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨x, IA, x', rfl, fun v hv => List.mem_append_left _ hv⟩
    · exact ⟨y, IB, y', rfl, fun v hv => List.mem_append_right _ hv⟩
  | single x y I =>
    intro q hq
    simp only [JSkel.paths, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact ⟨x, I, y, rfl, fun v hv => hv⟩

theorem JSkel.inner_sub (s : JSkel V) : ∀ v ∈ s.inner, ∃ q ∈ s.paths, ∃ a I b,
    q = a :: (I ++ [b]) ∧ v ∈ I := by
  cases s with
  | couple x x' y y' IA IB =>
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact ⟨_, by simp [JSkel.paths], x, IA, x', rfl, hv⟩
    · exact ⟨_, by simp [JSkel.paths], y, IB, y', rfl, hv⟩
  | single x y I =>
    intro v hv
    exact ⟨_, by simp [JSkel.paths], x, I, y, rfl, hv⟩

/-- The interior vertices of a labelling of an `A₀B₀`-system are exactly `V₀`. -/
theorem IsJLabel.mem_innerL_iff {A A₀ B B₀ : Finset V} {J : Finset (List V)}
    {L : List (JSkel V)} (hL : IsJLabel A B J L) (hQ : IsA0B0Sys A A₀ B B₀ J)
    (hcov : ∀ v ∈ A₀ ∪ B₀, ∃ p ∈ J, v ∈ p.tail.dropLast) (v : V) :
    v ∈ innerL L ↔ v ∈ A₀ ∪ B₀ := by
  constructor
  · intro hv
    obtain ⟨l, hl, hvl⟩ := List.mem_flatten.1 hv
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl
    obtain ⟨q, hq, a, I, b, rfl, hvI⟩ := s.inner_sub v hvl
    rcases hL.sub s hs _ hq with hJ | hJ
    · exact hQ.inner _ hJ v (by rw [tail_dropLast_split]; exact hvI)
    · refine hQ.inner _ hJ v ?_
      rw [reverse_split, tail_dropLast_split]
      exact List.mem_reverse.2 hvI
  · intro hv
    obtain ⟨p, hp, hvp⟩ := hcov v hv
    obtain ⟨s, hs, q, hq, hpq⟩ := hL.mem p hp
    obtain ⟨a, I, b, rfl, hI⟩ := s.paths_split q hq
    refine List.mem_flatten.2 ⟨s.inner, List.mem_map_of_mem hs, hI v ?_⟩
    rcases hpq with rfl | rfl
    · rwa [tail_dropLast_split] at hvp
    · rw [reverse_split, tail_dropLast_split] at hvp
      exact List.mem_reverse.1 hvp

/-- **Proposition 4.4.1 (ii)** for a balanced exceptional system `J ⊆ G`: if `D = segL S` is a
Hamilton cycle on `A ∪ B` consistent with `J* = jstar L` whose non-fictive pairs are edges of `G`,
then `D − J* + J` is a Hamilton cycle of `G` that contains every path of `J` and whose edges are
non-fictive edges of `D` or edges of `J`. -/
theorem prop_4_4_1_ii_bes [Fintype V] {G : SimpleGraph V} {A A₀ B B₀ : Finset V} {K : ℕ}
    {Acl Bcl : Fin K → Finset V} {i₁ i₂ i₃ i₄ : Fin K} {ε₀ : ℝ} {J : Finset (List V)}
    (hpart : IsPart4 A A₀ B B₀) (hP : IsPathSys G.Adj J)
    (hJ : IsBES A A₀ B B₀ Acl Bcl i₁ i₂ i₃ i₄ ε₀ J)
    (hAcl : ∀ i, Acl i ⊆ A) (hBcl : ∀ i, Bcl i ⊆ B)
    {L : List (JSkel V)} (hL : IsJLabel A B J L) {S : List (Seg V)}
    (hS : S.map Seg.pair = jstar L) (hD : (segL S).Nodup) (hDV : ∀ v, v ∈ segL S ↔ v ∈ A ∪ B)
    (hR : ∀ s ∈ S, s.tl.IsChain G.Adj) (hc : CycChain (fun s t => G.Adj s.last t.x) S) :
    ∃ D' : List V, D'.Nodup ∧ (∀ v, v ∈ D') ∧ CycChain G.Adj D' ∧
      CycChain (fun u v => (G.Adj u v ∧ (nfPair S u v ∨ nfPair S v u)) ∨ psAdj J u v) D' ∧
      ∀ p ∈ J, p <:+: D' ∨ p.reverse <:+: D' := by
  have hQ := isA0B0Sys_of_bes hP hJ hAcl hBcl
  have hinn := hL.mem_innerL_iff hQ hJ.cover
  have hdisj : ∀ v, v ∈ A ∪ B → v ∉ A₀ ∪ B₀ := by
    intro v hv hv0
    have h1 := hpart.disjoint_AB
    rcases mem_union.1 hv with h | h <;> rcases mem_union.1 hv0 with h' | h'
    · exact disjoint_left.1 hpart.1 h h'
    · exact disjoint_left.1 h1 (mem_union_left _ h) (mem_union_right _ h')
    · exact disjoint_left.1 h1 (mem_union_right _ h') (mem_union_left _ h)
    · exact disjoint_left.1 hpart.2.1 h h'
  have hnd : (segL S ++ innerL L).Nodup := by
    rw [List.nodup_append]
    refine ⟨hD, hL.nodup_innerL, fun a ha b hb hab => ?_⟩
    subst hab
    exact hdisj a ((hDV a).1 ha) ((hinn a).1 hb)
  obtain ⟨D', h1, h2, h3, h4⟩ := prop_4_4_1_ii hL hS hnd hR hc
  have hJG : ∀ u v, psAdj J u v → G.Adj u v := by
    rintro u v ⟨p, hp, h | h⟩
    · exact rel_of_pair_infix (hP.chain p hp) h
    · exact (rel_of_pair_infix (hP.chain p hp) h).symm
  refine ⟨D', h1, fun v => ?_, ?_, ?_, h4⟩
  · rw [h2, hDV, hinn]
    by_cases hv : v ∈ A ∪ A₀
    · rcases mem_union.1 hv with h | h
      · exact Or.inl (mem_union_left _ h)
      · exact Or.inr (mem_union_left _ h)
    · have : v ∈ B ∪ B₀ := by rw [← hpart.compl_eq]; exact mem_compl.2 hv
      rcases mem_union.1 this with h | h
      · exact Or.inl (mem_union_right _ h)
      · exact Or.inr (mem_union_right _ h)
  · unfold CycChain at h3 ⊢
    refine h3.imp fun u v h => ?_
    rcases h with h | h | h
    · exact h.1
    · exact h.1.symm
    · exact hJG u v h
  · unfold CycChain at h3 ⊢
    refine h3.imp fun u v h => ?_
    rcases h with h | h | h
    · exact Or.inl ⟨h.1, Or.inl h.2⟩
    · exact Or.inl ⟨h.1.symm, Or.inr h.2⟩
    · exact Or.inr h

/-- **Proposition 5.5.1** (directed version): `D_dir = segL S` is a directed Hamilton cycle on
`A ∪ B` traversing the fictive arcs `f₁, …, f_{s'}` of `J*_dir` in this order, and
`D − J* ⊆ G`. Then `D − J* + J` is a Hamilton cycle of `G`. (The directed cycle is the list in its
orientation; the statement is that of `prop_4_4_1_ii_bes`.) -/
theorem prop_5_5_1 [Fintype V] {G : SimpleGraph V} {A A₀ B B₀ : Finset V} {K : ℕ}
    {Acl Bcl : Fin K → Finset V} {i₁ i₂ i₃ i₄ : Fin K} {ε₀ : ℝ} {J : Finset (List V)}
    (hpart : IsPart4 A A₀ B B₀) (hP : IsPathSys G.Adj J)
    (hJ : IsBES A A₀ B B₀ Acl Bcl i₁ i₂ i₃ i₄ ε₀ J)
    (hAcl : ∀ i, Acl i ⊆ A) (hBcl : ∀ i, Bcl i ⊆ B)
    {L : List (JSkel V)} (hL : IsJLabel A B J L) {S : List (Seg V)}
    (hS : S.map Seg.pair = jstar L) (hD : (segL S).Nodup) (hDV : ∀ v, v ∈ segL S ↔ v ∈ A ∪ B)
    (hR : ∀ s ∈ S, s.tl.IsChain G.Adj) (hc : CycChain (fun s t => G.Adj s.last t.x) S) :
    ∃ D' : List V, D'.Nodup ∧ (∀ v, v ∈ D') ∧ CycChain G.Adj D' ∧
      CycChain (fun u v => (G.Adj u v ∧ (nfPair S u v ∨ nfPair S v u)) ∨ psAdj J u v) D' ∧
      ∀ p ∈ J, p <:+: D' ∨ p.reverse <:+: D' :=
  prop_4_4_1_ii_bes hpart hP hJ hAcl hBcl hL hS hD hDV hR hc

end CKLOT
