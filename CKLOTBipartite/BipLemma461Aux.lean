/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipStarBES
public import CKLOTBipartite.BipMatchings
public import CKLOTBipartite.BipCyclicSys

/-!
# Auxiliary facts for Lemma 4.6.1

* Labels: for a labelling `L` of `J` (`IsJLabel`), the tails of `J* = jstar L` are distinct and in
  `A`, the heads are distinct and in `B`, and every tail and head has a `J`-neighbour
  (`IsJLabel.jstar_mem`, `jstar_inj_fst`, `jstar_inj_snd`); hence `|J*|` is at most the number of
  vertices covered by `J` (`IsJLabel.length_jstar_le`), which is at most `2 e(J)`
  (`card_psAdj_verts_le`).
* `cast_finRotate`, `liftL` (lifting a list to a subtype), counting of index quadruples
  (`card_filter_quad_le`), reserve relations (`resRel_disjoint`, `resRel_sides`).
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-! ### Labels -/

theorem exists_succ_head (a b : V) (I : List V) : ∃ w, [a, w] <:+: a :: (I ++ [b]) := by
  cases I with
  | nil => exact ⟨b, List.infix_refl _⟩
  | cons c I => exact ⟨c, (List.prefix_iff_eq_take.2 (by simp)).isInfix⟩

theorem exists_pred_last (a b : V) (I : List V) : ∃ w, [w, b] <:+: a :: (I ++ [b]) := by
  obtain ⟨w, hw⟩ := exists_succ_head b a I.reverse
  refine ⟨w, pair_infix_reverse ?_⟩
  simpa using hw

theorem JSkel.fict_mem (s : JSkel V) : ∀ e ∈ s.fict, e.1 ∈ s.paths.flatten ∧
    e.2 ∈ s.paths.flatten := by
  cases s with
  | couple x x' y y' IA IB =>
    intro e he
    simp only [JSkel.fict, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [JSkel.paths]
  | single x y I =>
    intro e he
    simp only [JSkel.fict, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    simp [JSkel.paths]

theorem JSkel.fict_inj (s : JSkel V) (h : s.paths.flatten.Nodup) :
    ∀ e ∈ s.fict, ∀ e' ∈ s.fict, (e.1 = e'.1 ∨ e.2 = e'.2) → e = e' := by
  cases s with
  | couple x x' y y' IA IB =>
    intro e he e' he' hee
    simp only [JSkel.fict, List.mem_cons, List.not_mem_nil, or_false] at he he'
    simp only [JSkel.paths, List.flatten_cons, List.flatten_nil, List.append_nil] at h
    have hx : x ≠ x' := by
      intro hxx
      subst hxx
      have := (List.nodup_append.1 h).1
      simp [List.nodup_cons, List.nodup_append] at this
    have hy : y ≠ y' := by
      intro hyy
      subst hyy
      have := (List.nodup_append.1 h).2.1
      simp [List.nodup_cons, List.nodup_append] at this
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · rfl
    · exfalso
      rcases hee with h | h
      · exact hx h
      · exact hy h
    · exfalso
      rcases hee with h | h
      · exact hx h.symm
      · exact hy h.symm
    · rfl
  | single x y I =>
    intro e he e' he' _
    simp only [JSkel.fict, List.mem_cons, List.not_mem_nil, or_false] at he he'
    rw [he, he']

theorem mem_jstar {L : List (JSkel V)} {e : V × V} : e ∈ jstar L ↔ ∃ s ∈ L, e ∈ s.fict := by
  simp [jstar]

theorem jstar_inj : ∀ {L : List (JSkel V)}, (vertsL L).Nodup →
    ∀ e ∈ jstar L, ∀ e' ∈ jstar L, (e.1 = e'.1 ∨ e.2 = e'.2) → e = e'
  | [], _ => by simp [jstar]
  | s :: L, h => by
    intro e he e' he' hee
    have hv : vertsL (s :: L) = s.paths.flatten ++ vertsL L := by simp [vertsL]
    rw [hv, List.nodup_append] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [jstar_cons, List.mem_append] at he he'
    have hmem : ∀ f ∈ jstar L, f.1 ∈ vertsL L ∧ f.2 ∈ vertsL L := by
      intro f hf
      obtain ⟨t, ht, hft⟩ := mem_jstar.1 hf
      have := t.fict_mem f hft
      have hsub : t.paths.flatten ⊆ vertsL L := by
        intro v hv
        simp only [vertsL, List.mem_flatten, List.mem_map]
        exact ⟨_, ⟨t, ht, rfl⟩, hv⟩
      exact ⟨hsub this.1, hsub this.2⟩
    rcases he with he | he <;> rcases he' with he' | he'
    · exact s.fict_inj h1 e he e' he' hee
    · exfalso
      have k1 := s.fict_mem e he
      have k2 := hmem e' he'
      rcases hee with hee | hee
      · exact h3 _ k1.1 _ k2.1 hee
      · exact h3 _ k1.2 _ k2.2 hee
    · exfalso
      have k1 := s.fict_mem e' he'
      have k2 := hmem e he
      rcases hee with hee | hee
      · exact h3 _ k1.1 _ k2.1 hee.symm
      · exact h3 _ k1.2 _ k2.2 hee.symm
    · exact jstar_inj h2 e he e' he' hee

theorem psAdj_of_label {A B : Finset V} {J : Finset (List V)} {L : List (JSkel V)}
    (hL : IsJLabel A B J L) {s : JSkel V} (hs : s ∈ L) {q : List V} (hq : q ∈ s.paths) {u v : V}
    (huv : [u, v] <:+: q) : psAdj J u v := by
  rcases hL.sub s hs q hq with h | h
  · exact ⟨q, h, Or.inl huv⟩
  · exact ⟨q.reverse, h, Or.inr (by simpa using huv.reverse)⟩

/-- Tails of `J*` are in `A`, heads in `B`, and both have a `J`-neighbour. -/
theorem IsJLabel.jstar_mem {A B : Finset V} {J : Finset (List V)} {L : List (JSkel V)}
    (hL : IsJLabel A B J L) {e : V × V} (he : e ∈ jstar L) :
    e.1 ∈ A ∧ e.2 ∈ B ∧ (∃ w, psAdj J e.1 w) ∧ ∃ w, psAdj J e.2 w := by
  obtain ⟨s, hs, hes⟩ := mem_jstar.1 he
  have hE := hL.ends s hs
  cases s with
  | couple x x' y y' IA IB =>
    simp only [JSkel.fict, List.mem_cons, List.not_mem_nil, or_false] at hes
    simp only [JSkel.Ends] at hE
    have hq1 : x :: (IA ++ [x']) ∈ (JSkel.couple x x' y y' IA IB).paths := by simp [JSkel.paths]
    have hq2 : y :: (IB ++ [y']) ∈ (JSkel.couple x x' y y' IA IB).paths := by simp [JSkel.paths]
    rcases hes with rfl | rfl
    · obtain ⟨w, hw⟩ := exists_succ_head x x' IA
      obtain ⟨w', hw'⟩ := exists_succ_head y y' IB
      exact ⟨hE.1, hE.2.2.1, ⟨w, psAdj_of_label hL hs hq1 hw⟩, ⟨w', psAdj_of_label hL hs hq2 hw'⟩⟩
    · obtain ⟨w, hw⟩ := exists_pred_last x x' IA
      obtain ⟨w', hw'⟩ := exists_pred_last y y' IB
      exact ⟨hE.2.1, hE.2.2.2, ⟨w, (psAdj_of_label hL hs hq1 hw).symm⟩,
        ⟨w', (psAdj_of_label hL hs hq2 hw').symm⟩⟩
  | single x y I =>
    simp only [JSkel.fict, List.mem_cons, List.not_mem_nil, or_false] at hes
    simp only [JSkel.Ends] at hE
    subst hes
    have hq : x :: (I ++ [y]) ∈ (JSkel.single x y I).paths := by simp [JSkel.paths]
    obtain ⟨w, hw⟩ := exists_succ_head x y I
    obtain ⟨w', hw'⟩ := exists_pred_last x y I
    exact ⟨hE.1, hE.2, ⟨w, psAdj_of_label hL hs hq hw⟩, ⟨w', (psAdj_of_label hL hs hq hw').symm⟩⟩

theorem jstar_fst_nodup : ∀ {L : List (JSkel V)}, (vertsL L).Nodup → ((jstar L).map Prod.fst).Nodup
  | [], _ => by simp [jstar]
  | s :: L, h => by
    have hv : vertsL (s :: L) = s.paths.flatten ++ vertsL L := by simp [vertsL]
    rw [hv, List.nodup_append] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [jstar_cons, List.map_append, List.nodup_append]
    refine ⟨?_, jstar_fst_nodup h2, ?_⟩
    · rw [List.nodup_map_iff_inj_on]
      · intro e he e' he' hee
        exact s.fict_inj h1 e he e' he' (Or.inl hee)
      · cases s with
        | couple x x' y y' IA IB =>
          have hx : x ≠ x' := by
            intro hxx
            subst hxx
            simp only [JSkel.paths, List.flatten_cons, List.flatten_nil, List.append_nil] at h1
            have := (List.nodup_append.1 h1).1
            simp [List.nodup_cons, List.nodup_append] at this
          simp [JSkel.fict, hx]
        | single x y I => simp [JSkel.fict]
    · intro a ha b hb hab
      rw [List.mem_map] at ha hb
      obtain ⟨e, he, rfl⟩ := ha
      obtain ⟨e', he', rfl⟩ := hb
      obtain ⟨t, ht, hft⟩ := mem_jstar.1 he'
      have k1 := (s.fict_mem e he).1
      have k2 : e'.1 ∈ vertsL L := by
        have := (t.fict_mem e' hft).1
        simp only [vertsL, List.mem_flatten, List.mem_map]
        exact ⟨_, ⟨t, ht, rfl⟩, this⟩
      exact h3 _ k1 _ k2 hab

theorem jstar_nodup {L : List (JSkel V)} (h : (vertsL L).Nodup) : (jstar L).Nodup :=
  (jstar_fst_nodup h).of_map _

theorem jstar_ne_nil {A B : Finset V} {J : Finset (List V)} {L : List (JSkel V)}
    (hL : IsJLabel A B J L) {p : List V} (hp : p ∈ J) : jstar L ≠ [] := by
  obtain ⟨s, hs, -⟩ := hL.mem p hp
  intro h
  have : s.fict = [] := by
    rw [jstar, List.flatten_eq_nil_iff] at h
    exact h _ (List.mem_map_of_mem hs)
  cases s <;> simp [JSkel.fict] at this

variable [Fintype V]

theorem IsJLabel.length_jstar_le {A B : Finset V} {J : Finset (List V)} {L : List (JSkel V)}
    (hL : IsJLabel A B J L) :
    (jstar L).length ≤ #(univ.filter fun v => ∃ w, psAdj J v w) := by
  have hnd : ((jstar L).map Prod.fst).Nodup := jstar_fst_nodup hL.nodup
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hnd]
  refine card_le_card fun v hv => ?_
  rw [List.mem_toFinset, List.mem_map] at hv
  obtain ⟨e, he, rfl⟩ := hv
  exact mem_filter.2 ⟨mem_univ _, (hL.jstar_mem he).2.2.1⟩

theorem card_psAdj_verts_le {R : V → V → Prop} {J : Finset (List V)} (hP : IsPathSys R J) :
    #(univ.filter fun v => ∃ w, psAdj J v w) ≤ 2 * #(orientPairs (psGraph J) univ) := by
  rw [← card_pairs_eq_two_mul]
  refine (card_le_card fun v hv => ?_).trans (card_image_le (f := Prod.fst))
  obtain ⟨w, hw⟩ := (mem_filter.1 hv).2
  exact mem_image.2 ⟨(v, w), (mem_pairs (psGraph J)).2 ⟨mem_univ _, mem_univ _,
    (psGraph_adj_of_nodup hP).2 hw⟩, rfl⟩

/-! ### Miscellaneous -/

omit [DecidableEq V] [Fintype V] in
theorem cast_finRotate {n N : ℕ} (h : n = N) (t : Fin n) :
    Fin.cast h (finRotate n t) = finRotate N (Fin.cast h t) := by
  subst h; rfl

/-- Lift a list of `V` to the subtype `{v // v ∈ S}` (dropping the other elements). -/
def liftL (S : Finset V) (l : List V) : List {v // v ∈ S} :=
  l.filterMap fun v => if h : v ∈ S then some ⟨v, h⟩ else none

omit [Fintype V] in
theorem map_val_liftL (S : Finset V) : ∀ (l : List V), (∀ v ∈ l, v ∈ S) →
    (liftL S l).map Subtype.val = l
  | [], _ => rfl
  | v :: l, h => by
    have hv : v ∈ S := h v List.mem_cons_self
    have ih := map_val_liftL S l fun w hw => h w (List.mem_cons_of_mem _ hw)
    simp only [liftL, List.filterMap_cons, dite_eq_left hv, List.map_cons] at ih ⊢
    rw [ih]

omit [Fintype V] in
theorem mem_liftL {S : Finset V} {l : List V} {x : {v // v ∈ S}} : x ∈ liftL S l ↔ x.1 ∈ l := by
  simp only [liftL, List.mem_filterMap]
  constructor
  · rintro ⟨v, hv, h⟩
    split_ifs at h with hS
    cases h
    exact hv
  · intro h
    exact ⟨x.1, h, by simp⟩

omit [DecidableEq V] [Fintype V] in
/-- Counting index quadruples meeting given sets. -/
theorem card_filter_quad_le {K c : ℕ} (SA SB : Finset (Fin K)) :
    #(univ.filter fun s : (Fin K × Fin K × Fin K × Fin K) × Fin c =>
      s.1.1 ∈ SA ∨ s.1.2.1 ∈ SA ∨ s.1.2.2.1 ∈ SB ∨ s.1.2.2.2 ∈ SB) ≤
      (2 * #SA + 2 * #SB) * (K ^ 3 * c) := by
  classical
  set U : Finset (Fin K) := univ with hU
  set C : Finset (Fin c) := univ with hC
  have hsub : (univ.filter fun s : (Fin K × Fin K × Fin K × Fin K) × Fin c =>
      s.1.1 ∈ SA ∨ s.1.2.1 ∈ SA ∨ s.1.2.2.1 ∈ SB ∨ s.1.2.2.2 ∈ SB) ⊆
      ((SA ×ˢ (U ×ˢ (U ×ˢ U))) ×ˢ C ∪ (U ×ˢ (SA ×ˢ (U ×ˢ U))) ×ˢ C) ∪
      ((U ×ˢ (U ×ˢ (SB ×ˢ U))) ×ˢ C ∪ (U ×ˢ (U ×ˢ (U ×ˢ SB))) ×ˢ C) := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    simp only [hU, hC, mem_union, mem_product, mem_univ, and_true, true_and]
    tauto
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  have h1 := card_union_le ((SA ×ˢ (U ×ˢ (U ×ˢ U))) ×ˢ C) ((U ×ˢ (SA ×ˢ (U ×ˢ U))) ×ˢ C)
  have h2 := card_union_le ((U ×ˢ (U ×ˢ (SB ×ˢ U))) ×ˢ C) ((U ×ˢ (U ×ˢ (U ×ˢ SB))) ×ˢ C)
  have hUc : #U = K := by rw [hU, card_univ, Fintype.card_fin]
  have hCc : #C = c := by rw [hC, card_univ, Fintype.card_fin]
  simp only [card_product, hUc, hCc] at h1 h2
  have e : (2 * #SA + 2 * #SB) * (K ^ 3 * c) =
      (#SA * (K * (K * K)) * c + K * (#SA * (K * K)) * c) +
      (K * (K * (#SB * K)) * c + K * (K * (K * #SB)) * c) := by ring
  omega

end CKLOT

namespace CKLOT

open Finset

variable {V : Type*} [DecidableEq V]

section Res

variable {K : ℕ} {Acl Bcl : Fin K → Finset V}

/-- Two reserves with disjoint pair sets have disjoint reserve relations. -/
theorem resRel_disjoint (hAA : Pairwise fun i j => Disjoint (Acl i) (Acl j))
    (hBB : Pairwise fun i j => Disjoint (Bcl i) (Bcl j)) (hAB : ∀ i j, Disjoint (Acl i) (Bcl j))
    {E1 E2 : Fin K → Fin K → Finset (V × V)}
    (h1 : ∀ a b, ∀ p ∈ E1 a b, p.1 ∈ Acl a ∧ p.2 ∈ Bcl b)
    (h2 : ∀ a b, ∀ p ∈ E2 a b, p.1 ∈ Acl a ∧ p.2 ∈ Bcl b)
    (hd : ∀ a b, Disjoint (E1 a b) (E2 a b)) {u w : V} (r1 : resRel E1 u w) (r2 : resRel E2 u w) :
    False := by
  obtain ⟨a, b, h | h⟩ := r1
  · obtain ⟨hu, hw⟩ := h1 a b _ h
    have := (resRel_cases hAA hBB hAB h2 hu hw).1 r2
    exact disjoint_left.1 (hd a b) h this
  · obtain ⟨hw, hu⟩ := h1 a b _ h
    have := (resRel_cases hAA hBB hAB h2 hw hu).1 r2.symm
    exact disjoint_left.1 (hd a b) h this

omit [DecidableEq V] in
/-- A reserve pair joins an `A`-cluster and a `B`-cluster. -/
theorem resRel_sides {E : Fin K → Fin K → Finset (V × V)}
    (h1 : ∀ a b, ∀ p ∈ E a b, p.1 ∈ Acl a ∧ p.2 ∈ Bcl b) {u w : V} (r : resRel E u w) :
    ((∃ a, u ∈ Acl a) ∧ ∃ b, w ∈ Bcl b) ∨ ((∃ b, u ∈ Bcl b) ∧ ∃ a, w ∈ Acl a) := by
  obtain ⟨a, b, h | h⟩ := r
  · exact Or.inl ⟨⟨a, (h1 a b _ h).1⟩, ⟨b, (h1 a b _ h).2⟩⟩
  · exact Or.inr ⟨⟨b, (h1 a b _ h).2⟩, ⟨a, (h1 a b _ h).1⟩⟩

end Res

end CKLOT
