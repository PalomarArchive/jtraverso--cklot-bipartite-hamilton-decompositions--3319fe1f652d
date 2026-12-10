/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipStarLabel
public import CKLOTTwoCliques.TwoCliques.EllSegments

/-!
# Consistent presentations of the Hamilton cycles of Lemma 5.4.1 (proof of Lemma 4.6.1)

Lemma 5.4.1 (`exists_gen_cyclic_hamilton`) returns a cyclic enumeration `T` of a directed Hamilton
cycle (successor function `σ`) which contains the path sequence `PS s` and visits a prescribed list
of non-tails in order. In the bipartite case the path sequence contains the paths `x_r → y_r → a_r`
(`x_r y_r` fictive, `a_r ∈ A_{i₁}`), and the ordered list is `a₁, …, a_{s'}`. Here we turn this
into the presentation `segL S = x₁ y₁ W₁ x₂ y₂ W₂ ⋯` used by Proposition 5.5.1 (`prop_5_5_1`):

* `sublist_fst_of_triples`: if the `a_r` occur in order and `x_r y_r a_r` are consecutive, the
  `x_r` occur in order;
* `exists_rot_triples`: rotate `T` so that it starts at `x₁` (keeping the order of the `x_r`);
* `exists_segs_split`: cut a list starting at `x₁` at the `x_r`;
* `exists_consistent_segs`: the combination; every non-fictive consecutive pair `(u, v)` of the
  presentation is an arc `σ u = v` of the cycle with `u` not a fictive tail.
-/

@[expose] public section

namespace CKLOT

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-! ### Generic list facts -/

/-- In a duplicate-free list, the predecessor of the first entry of `v :: l₂` is the last entry
of `l₁`. -/
theorem getLast?_of_pair_infix {u v : V} {l₁ l₂ : List V} (hnd : (l₁ ++ v :: l₂).Nodup)
    (h : [u, v] <:+: l₁ ++ v :: l₂) : l₁.getLast? = some u := by
  have hv1 : v ∉ l₁ := fun hv => (List.nodup_append.1 hnd).2.2 v hv v List.mem_cons_self rfl
  have hv2 : v ∉ l₂ := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  rcases pair_infix_append.1 h with h1 | h1 | ⟨h1, -⟩
  · exact absurd (mem_of_pair_infix h1).2 hv1
  · rcases pair_infix_cons.1 h1 with ⟨e, -⟩ | h2
    · exact absurd e.symm (ne_of_pair_infix hnd h)
    · exact absurd (mem_of_pair_infix h2).2 hv2
  · exact h1

/-- A consecutive pair of `l₁ ++ l₂` whose second entry lies in `l₂` lies in `l₂`, unless it is
the junction. -/
theorem pair_infix_right {u v : V} {l₁ l₂ : List V} (hnd : (l₁ ++ l₂).Nodup) (hv : v ∈ l₂)
    (hlast : l₁.getLast? ≠ some u) (h : [u, v] <:+: l₁ ++ l₂) : [u, v] <:+: l₂ := by
  rcases pair_infix_append.1 h with h | h | ⟨h1, -⟩
  · exact absurd hv fun hv' => (List.nodup_append.1 hnd).2.2 v (mem_of_pair_infix h).2 v hv' rfl
  · exact h
  · exact absurd h1 hlast

/-- A consecutive pair whose first entry is not in `l₁` lies in `l₂`. -/
theorem pair_infix_right' {u v : V} {l₁ l₂ : List V} (hu : u ∉ l₁) (h : [u, v] <:+: l₁ ++ l₂) :
    [u, v] <:+: l₂ := by
  rcases pair_infix_append.1 h with h | h | ⟨h1, -⟩
  · exact absurd (mem_of_pair_infix h).1 hu
  · exact h
  · exact absurd (List.mem_of_mem_getLast? h1) hu

/-! ### The order of the fictive tails -/

/-- Triples `(x, y, a)`: distinct `a`, and `x`, `y` never equal to an `a`, `y` never equal to an
`x`. -/
def TripDistinct (tr : List (V × V × V)) : Prop :=
  tr.Nodup ∧ ∀ t ∈ tr, ∀ t' ∈ tr, (t.2.2 = t'.2.2 → t = t') ∧ t.1 ≠ t'.2.2 ∧ t.2.1 ≠ t'.2.2 ∧
    t.2.1 ≠ t'.1

theorem TripDistinct.tail {t : V × V × V} {tr : List (V × V × V)} (h : TripDistinct (t :: tr)) :
    TripDistinct tr :=
  ⟨(List.nodup_cons.1 h.1).2, fun a ha b hb =>
    h.2 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩

/-- If the `a`'s occur in order and `x y`, `y a` are consecutive, the `x`'s occur in order. -/
theorem sublist_fst_of_triples : ∀ (tr : List (V × V × V)) (Q : List V), Q.Nodup →
    TripDistinct tr → (∀ t ∈ tr, [t.1, t.2.1] <:+: Q ∧ [t.2.1, t.2.2] <:+: Q) →
    (tr.map (·.2.2)).Sublist Q → (tr.map (·.1)).Sublist Q
  | [], _, _, _, _, _ => by simp
  | t :: tr, Q, hQ, hd, hp, hs => by
    obtain ⟨x, y, a⟩ := t
    have ha : a ∈ Q := hs.subset (by simp)
    obtain ⟨Q₁, Q₂, rfl⟩ := List.append_of_mem ha
    have haQ₁ : a ∉ Q₁ := fun h => (List.nodup_append.1 hQ).2.2 a h a List.mem_cons_self rfl
    have hs₂ : (tr.map (·.2.2)).Sublist Q₂ := sublist_of_cons_sublist_append haQ₁ (by simpa using hs)
    have hya := (hp (x, y, a) List.mem_cons_self).2
    obtain ⟨Q₀, rfl⟩ := exists_eq_append_of_getLast? (getLast?_of_pair_infix hQ hya)
    have hQ' : (Q₀ ++ y :: (a :: Q₂)).Nodup := by simpa using hQ
    have hxy : [x, y] <:+: Q₀ ++ y :: (a :: Q₂) := by
      simpa using (hp (x, y, a) List.mem_cons_self).1
    obtain ⟨Q', rfl⟩ := exists_eq_append_of_getLast? (getLast?_of_pair_infix hQ' hxy)
    have hnd : ((Q' ++ [x, y, a]) ++ Q₂).Nodup := by simpa using hQ
    have hQ₂ : Q₂.Nodup := (List.nodup_append.1 hnd).2.1
    have hlast : (Q' ++ [x, y, a]).getLast? = some a := by simp
    have hp' : ∀ t ∈ tr, [t.1, t.2.1] <:+: Q₂ ∧ [t.2.1, t.2.2] <:+: Q₂ := by
      intro t ht
      have ht' : t ∈ (x, y, a) :: tr := List.mem_cons_of_mem _ ht
      obtain ⟨h1, h2⟩ := hp t ht'
      have e1 : Q' ++ [x] ++ [y] ++ a :: Q₂ = (Q' ++ [x, y, a]) ++ Q₂ := by simp
      rw [e1] at h1 h2
      have hd' := hd.2 t ht' (x, y, a) List.mem_cons_self
      have haQ : t.2.2 ∈ Q₂ := hs₂.subset (List.mem_map_of_mem ht)
      have k2 : [t.2.1, t.2.2] <:+: Q₂ := pair_infix_right hnd haQ
        (by rw [hlast]; exact fun e => hd'.2.2.1 (Option.some_inj.1 e).symm) h2
      have k1 : [t.1, t.2.1] <:+: Q₂ := pair_infix_right hnd (mem_of_pair_infix k2).1
        (by rw [hlast]; exact fun e => hd'.2.1 (Option.some_inj.1 e).symm) h1
      exact ⟨k1, k2⟩
    have ih := sublist_fst_of_triples tr Q₂ hQ₂ hd.tail hp' hs₂
    have : (x :: tr.map (·.1)).Sublist (x :: y :: a :: Q₂) :=
      ((ih.cons a).cons y).cons₂ x
    simpa using this.trans (List.sublist_append_right Q' _)

/-! ### Rotating to the first fictive tail -/

theorem sublist_of_sublist_append_disjoint {l l₁ l₂ : List V} (h : l.Sublist (l₁ ++ l₂))
    (hd : ∀ v ∈ l, v ∉ l₂) : l.Sublist l₁ := by
  have e : l.filter (fun v => v ∉ l₂) = l := List.filter_eq_self.2 fun v hv => by simpa using hd v hv
  have h2 := h.filter (fun v => v ∉ l₂)
  rw [e, List.filter_append] at h2
  have e2 : l₂.filter (fun v => v ∉ l₂) = [] := List.filter_eq_nil_iff.2 fun v hv => by simpa using hv
  rw [e2, List.append_nil] at h2
  exact h2.trans (List.filter_sublist)

/-- Rotate a cyclic enumeration of a directed cycle (successor function `σ`, injective) so that it
starts at the first fictive tail `x₁`; the fictive tails then occur in order. -/
theorem exists_rot_triples {σ : V → V} (hσ : Function.Injective σ) {T : List V}
    (hT : T.Nodup) (hch : CycChain (fun u w => σ u = w) T) {x₁ y₁ a₁ : V}
    {tr : List (V × V × V)} (hd : TripDistinct ((x₁, y₁, a₁) :: tr))
    (hσt : ∀ t ∈ (x₁, y₁, a₁) :: tr, σ t.1 = t.2.1 ∧ σ t.2.1 = t.2.2)
    (hmem : ∀ t ∈ (x₁, y₁, a₁) :: tr, t.1 ∈ T ∧ t.2.1 ∈ T)
    (hs : (((x₁, y₁, a₁) :: tr).map (·.2.2)).Sublist T) :
    ∃ T₁ : List V, T₁.Nodup ∧ (∀ v, v ∈ T₁ ↔ v ∈ T) ∧ CycChain (fun u w => σ u = w) T₁ ∧
      T₁.head? = some x₁ ∧ (∀ t ∈ (x₁, y₁, a₁) :: tr, [t.1, t.2.1] <:+: T₁) ∧
      (((x₁, y₁, a₁) :: tr).map (·.1)).Sublist T₁ := by
  have h0 : (x₁, y₁, a₁) ∈ (x₁, y₁, a₁) :: tr := List.mem_cons_self
  have hm := hd.2 _ h0 _ h0
  simp only [ne_eq] at hm
  have hσ1 := (hσt _ h0).1
  have hσ2 := (hσt _ h0).2
  simp only at hσ1 hσ2
  have ha₁ : a₁ ∈ T := hs.subset (by simp)
  obtain ⟨U, W, rfl⟩ := List.append_of_mem ha₁
  have haU : a₁ ∉ U := fun h => (List.nodup_append.1 hT).2.2 a₁ h a₁ List.mem_cons_self rfl
  have hrot := cycChain_rotate hch
  set P := a₁ :: (W ++ U) with hP
  have hperm : P.Perm (U ++ a₁ :: W) :=
    (List.perm_append_comm.cons a₁).trans List.perm_middle.symm
  have hPnd : P.Nodup := hperm.nodup_iff.2 hT
  have hPch : (P ++ [a₁]).IsChain (fun u w => σ u = w) := by simpa [hP] using hrot
  have hy₁P : y₁ ∈ P := hperm.mem_iff.2 (hmem _ h0).2
  -- the last element of `P` is `y₁`
  obtain ⟨z, hz⟩ : ∃ z, P.getLast? = some z := by
    rcases h : P.getLast? with _ | z
    · simp [hP] at h
    · exact ⟨z, rfl⟩
  obtain ⟨P₀, hP₀⟩ := exists_eq_append_of_getLast? hz
  have hzσ : σ z = a₁ := by
    rw [hP₀] at hPch
    exact rel_of_pair_infix (R := fun u w => σ u = w) hPch ⟨P₀, [], by simp⟩
  have hzy : z = y₁ := hσ (hzσ.trans hσ2.symm)
  subst hzy
  -- the one before is `x₁`
  have hP₀ne : P₀ ≠ [] := by
    rintro rfl
    have : P = [z] := hP₀
    rw [hP] at this
    simp at this
    exact hm.2.2.1 this.1.symm
  obtain ⟨w, hw⟩ : ∃ w, P₀.getLast? = some w := by
    rcases h : P₀.getLast? with _ | w
    · exact absurd (List.getLast?_eq_none_iff.1 h) hP₀ne
    · exact ⟨w, rfl⟩
  obtain ⟨P₁, hP₁⟩ := exists_eq_append_of_getLast? hw
  have hwσ : σ w = z := by
    rw [hP₀, hP₁] at hPch
    exact rel_of_pair_infix (R := fun u w => σ u = w) hPch ⟨P₁, [a₁], by simp⟩
  have hwx : w = x₁ := hσ (hwσ.trans hσ1.symm)
  subst hwx
  obtain ⟨Q, hQ⟩ : ∃ Q, P₁ = a₁ :: Q := by
    rcases P₁ with _ | ⟨b, Q⟩
    · have : P = [w, z] := by rw [hP₀, hP₁]; simp
      rw [hP] at this
      simp at this
      exact absurd this.1.symm hm.2.1
    · have : P = b :: (Q ++ [w, z]) := by rw [hP₀, hP₁]; simp
      rw [hP] at this
      simp only [List.cons.injEq] at this
      exact ⟨Q, by rw [this.1]⟩
  subst hQ
  have hPQ : P = (a₁ :: Q) ++ [w, z] := by rw [hP₀, hP₁]; simp
  have hPnd' : ((a₁ :: Q) ++ [w, z]).Nodup := hPQ ▸ hPnd
  have hch2 : ((a₁ :: Q ++ [w]) ++ [z, a₁]).IsChain (fun u w => σ u = w) := by
    have e : (a₁ :: Q ++ [w]) ++ [z, a₁] = P ++ [a₁] := by rw [hPQ]; simp
    rw [e]; exact hPch
  have hQch : (a₁ :: Q ++ [w]).IsChain (fun u w => σ u = w) := (List.isChain_append.1 hch2).1
  have hQ'ch : (a₁ :: Q).IsChain (fun u w => σ u = w) := (List.isChain_append.1 hQch).1
  have hQnd : (a₁ :: Q).Nodup := (List.nodup_append.1 hPnd').1
  have hT₁perm : (w :: z :: a₁ :: Q).Perm ((a₁ :: Q) ++ [w, z]) := by
    simpa using (List.perm_append_comm (l₁ := [w, z]) (l₂ := a₁ :: Q))
  have hmemQ : ∀ v, v ∈ P → v ≠ w → v ≠ z → v ∈ a₁ :: Q := by
    intro v hv h1 h2
    rw [hPQ] at hv
    rcases List.mem_append.1 hv with h | h
    · exact h
    · simp at h; tauto
  have hQinf : (a₁ :: Q) <:+: w :: z :: a₁ :: Q := ⟨[w, z], [], by simp⟩
  -- the `a`'s of the other triples lie in `a₁ :: Q`, in order
  have hsW : (tr.map (·.2.2)).Sublist W := sublist_of_cons_sublist_append haU (by simpa using hs)
  have hsQ : (tr.map (·.2.2)).Sublist (a₁ :: Q) := by
    have h1 : (tr.map (·.2.2)).Sublist ((a₁ :: Q) ++ [w, z]) := by
      rw [← hPQ, hP]
      exact (hsW.trans (List.sublist_append_left W U)).cons a₁
    refine sublist_of_sublist_append_disjoint h1 fun v hv => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
    have k := hd.2 (w, z, a₁) h0 t (List.mem_cons_of_mem _ ht)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨Ne.symm k.2.1, Ne.symm k.2.2.1⟩
  have hpairs : ∀ t ∈ tr, [t.1, t.2.1] <:+: a₁ :: Q ∧ [t.2.1, t.2.2] <:+: a₁ :: Q := by
    intro t ht
    have ht' : t ∈ (w, z, a₁) :: tr := List.mem_cons_of_mem _ ht
    have k := hd.2 t ht' (w, z, a₁) h0
    have k' := hd.2 (w, z, a₁) h0 t ht'
    have hne : t ≠ (w, z, a₁) := fun e => (List.nodup_cons.1 hd.1).1 (e ▸ ht)
    have haQ : t.2.2 ∈ a₁ :: Q := hsQ.subset (List.mem_map_of_mem ht)
    have hah : (a₁ :: Q).head? ≠ some t.2.2 := by
      simp only [List.head?_cons, ne_eq, Option.some.injEq]
      exact fun e => hne (k.1 e.symm)
    obtain ⟨u, hu⟩ := exists_pred haQ hah
    have hu' : u = t.2.1 := hσ ((rel_of_pair_infix (R := fun u w => σ u = w) hQ'ch hu).trans (hσt t ht').2.symm)
    subst hu'
    have hyQ : t.2.1 ∈ a₁ :: Q := (mem_of_pair_infix hu).1
    have hyh : (a₁ :: Q).head? ≠ some t.2.1 := by
      simp only [List.head?_cons, ne_eq, Option.some.injEq]
      exact fun e => k.2.2.1 e.symm
    obtain ⟨u', hu'⟩ := exists_pred hyQ hyh
    have hu'' : u' = t.1 := hσ ((rel_of_pair_infix (R := fun u w => σ u = w) hQ'ch hu').trans (hσt t ht').1.symm)
    subst hu''
    exact ⟨hu', hu⟩
  have hxs : (tr.map (·.1)).Sublist (a₁ :: Q) :=
    sublist_fst_of_triples tr (a₁ :: Q) hQnd hd.tail hpairs hsQ
  refine ⟨w :: z :: a₁ :: Q, hT₁perm.nodup_iff.2 hPnd', fun v => ?_, ?_, rfl, ?_, ?_⟩
  · rw [hT₁perm.mem_iff, ← hPQ, hperm.mem_iff]
  · unfold CycChain
    simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.isChain_cons_cons]
    refine ⟨hσ1, hσ2, ?_⟩
    simpa using hQch
  · intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨[], a₁ :: Q, by simp⟩
    · exact (hpairs t ht).1.trans hQinf
  · simpa using (hxs.cons z).cons₂ w

/-! ### Cutting at the fictive tails -/

/-- Cutting a list that starts at the first fictive tail into segments `x_r y_r W_r`. -/
theorem exists_segs_split : ∀ (F' : List (V × V)) (x y : V) (T : List V), T.Nodup →
    T.head? = some x → (∀ p ∈ (x, y) :: F', [p.1, p.2] <:+: T) →
    (((x, y) :: F').map Prod.fst).Sublist T →
    (∀ p ∈ (x, y) :: F', ∀ p' ∈ (x, y) :: F', p.2 ≠ p'.1) →
    ∃ S : List (Seg V), S.map Seg.pair = (x, y) :: F' ∧ segL S = T ∧
      ∀ s ∈ S, ∀ v ∈ s.tl, v ∉ ((x, y) :: F').map Prod.fst
  | F', x, y, [], _, h, _, _, _ => by simp at h
  | F', x, y, x' :: T, hnd, hh, hpair, hsub, hdis => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hxT : x' ∉ T := (List.nodup_cons.1 hnd).1
    have hTnd : T.Nodup := (List.nodup_cons.1 hnd).2
    have hxy := hpair _ List.mem_cons_self
    simp only at hxy
    obtain ⟨T₂, rfl⟩ : ∃ T₂, T = y :: T₂ := by
      rcases pair_infix_cons.1 hxy with ⟨-, h⟩ | h
      · rcases T with _ | ⟨b, T₂⟩
        · simp at h
        · simp only [List.head?_cons, Option.some.injEq] at h
          exact ⟨T₂, by rw [h]⟩
      · exact absurd (mem_of_pair_infix h).1 hxT
    have hsub' : (F'.map Prod.fst).Sublist (y :: T₂) := by simpa using hsub
    rcases F' with _ | ⟨⟨x₂, y₂⟩, F''⟩
    · refine ⟨[⟨x', y, T₂⟩], by simp [Seg.pair], by simp [segL, Seg.list], ?_⟩
      intro s hs v hv
      simp only [List.mem_singleton] at hs
      subst hs
      simp only [List.map_cons, List.map_nil, List.mem_singleton]
      rintro rfl
      exact hxT hv
    · have hx₂ : x₂ ∈ y :: T₂ := hsub'.subset (by simp)
      have hx₂y : x₂ ≠ y := fun e => hdis (x', y) List.mem_cons_self (x₂, y₂) (by simp) e.symm
      have hx₂T₂ : x₂ ∈ T₂ := by
        rcases List.mem_cons.1 hx₂ with h | h
        · exact absurd h hx₂y
        · exact h
      obtain ⟨W, R, rfl⟩ := List.append_of_mem hx₂T₂
      have hnd2 : (x' :: y :: W ++ x₂ :: R).Nodup := by simpa using hnd
      have hx₂W : x₂ ∉ x' :: y :: W := fun h =>
        (List.nodup_append.1 hnd2).2.2 x₂ h x₂ List.mem_cons_self rfl
      have hsub2 : (x₂ :: F''.map Prod.fst).Sublist (y :: W ++ x₂ :: R) := by simpa using hsub'
      have hsR : (F''.map Prod.fst).Sublist R :=
        sublist_of_cons_sublist_append (fun h => hx₂W (List.mem_cons_of_mem _ h)) hsub2
      have hRnd : (x₂ :: R).Nodup := (List.nodup_append.1 hnd2).2.1
      have hdisjR : ∀ v ∈ x₂ :: R, v ∉ x' :: y :: W := fun v hv h =>
        (List.nodup_append.1 hnd2).2.2 v h v hv rfl
      have hpair' : ∀ p ∈ (x₂, y₂) :: F'', [p.1, p.2] <:+: x₂ :: R := by
        intro p hp
        have h1 := hpair p (List.mem_cons_of_mem _ hp)
        have e : x' :: y :: (W ++ x₂ :: R) = (x' :: y :: W) ++ (x₂ :: R) := by simp
        rw [e] at h1
        refine pair_infix_right' ?_ h1
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hx₂W
        · exact hdisjR p.1 (List.mem_cons_of_mem _ (hsR.subset (List.mem_map_of_mem hp)))
      have hsub3 : (((x₂, y₂) :: F'').map Prod.fst).Sublist (x₂ :: R) := by
        simpa using hsR.cons₂ x₂
      have hdis' : ∀ p ∈ (x₂, y₂) :: F'', ∀ p' ∈ (x₂, y₂) :: F'', p.2 ≠ p'.1 :=
        fun p hp p' hp' => hdis p (List.mem_cons_of_mem _ hp) p' (List.mem_cons_of_mem _ hp')
      obtain ⟨S, hS1, hS2, hS3⟩ := exists_segs_split F'' x₂ y₂ (x₂ :: R) hRnd rfl hpair' hsub3 hdis'
      refine ⟨⟨x', y, W⟩ :: S, by simp [Seg.pair, hS1], by simp [segL, Seg.list, ← hS2], ?_⟩
      intro s hs v hv
      have hxsR : ∀ u ∈ ((x₂, y₂) :: F'').map Prod.fst, u ∈ x₂ :: R := fun u hu =>
        hsub3.subset hu
      rcases List.mem_cons.1 hs with rfl | hs
      · simp only [Seg.tl] at hv
        intro hmem
        have hmem' : v = x' ∨ v ∈ ((x₂, y₂) :: F'').map Prod.fst := by simpa using hmem
        rcases hmem' with rfl | h
        · refine hxT ?_
          rcases List.mem_cons.1 hv with h | h
          · rw [h]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
        · exact hdisjR v (hxsR v h) (List.mem_cons_of_mem _ hv)
      · have h1 := hS3 s hs v hv
        have hvT : v ∈ x₂ :: R := by
          rw [← hS2]
          exact List.mem_flatten.2 ⟨s.list, List.mem_map_of_mem hs,
            List.mem_cons_of_mem _ hv⟩
        intro hmem
        have hmem' : v = x' ∨ v ∈ ((x₂, y₂) :: F'').map Prod.fst := by simpa using hmem
        rcases hmem' with rfl | h
        · exact hdisjR _ hvT List.mem_cons_self
        · exact h1 h

/-! ### The combination -/

theorem getLast?_seg_list (s : Seg V) : s.list.getLast? = some s.last := by
  simp only [Seg.list, Seg.last, Seg.tl]
  rw [List.getLast?_cons_cons]
  exact List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)

/-- **Consistent presentation** of the Hamilton cycle `T` (successor `σ`): it contains the paths
`x_r → y_r → a_r` and visits `a₁, …, a_{s'}` in this order. -/
theorem exists_consistent_segs {σ : V → V} (hσ : Function.Injective σ) {T : List V}
    (hT : T.Nodup) (hch : CycChain (fun u w => σ u = w) T) {tr : List (V × V × V)}
    (hne : tr ≠ []) (hd : TripDistinct tr) (hσt : ∀ t ∈ tr, σ t.1 = t.2.1 ∧ σ t.2.1 = t.2.2)
    (hmem : ∀ t ∈ tr, t.1 ∈ T ∧ t.2.1 ∈ T) (hs : (tr.map (·.2.2)).Sublist T) :
    ∃ S : List (Seg V), S.map Seg.pair = tr.map (fun t => (t.1, t.2.1)) ∧ (segL S).Nodup ∧
      (∀ v, v ∈ segL S ↔ v ∈ T) ∧
      ∀ u v, nfPair S u v → σ u = v ∧ u ∉ tr.map (·.1) := by
  obtain ⟨⟨x₁, y₁, a₁⟩, tr', rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨T₁, h1, h2, h3, h4, h5, h6⟩ := exists_rot_triples hσ hT hch hd hσt hmem hs
  have hF : ∀ p ∈ (x₁, y₁) :: tr'.map (fun t => (t.1, t.2.1)), ∃ t ∈ (x₁, y₁, a₁) :: tr',
      p = (t.1, t.2.1) := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
      exact ⟨t, List.mem_cons_of_mem _ ht, rfl⟩
  obtain ⟨S, hS1, hS2, hS3⟩ := exists_segs_split (tr'.map fun t => (t.1, t.2.1)) x₁ y₁ T₁ h1 h4
    (fun p hp => by obtain ⟨t, ht, rfl⟩ := hF p hp; exact h5 t ht)
    (by simpa [List.map_map, Function.comp_def] using h6)
    (fun p hp p' hp' => by
      obtain ⟨t, ht, rfl⟩ := hF p hp
      obtain ⟨t', ht', rfl⟩ := hF p' hp'
      exact (hd.2 t ht t' ht').2.2.2)
  have hfst : ((x₁, y₁) :: tr'.map (fun t => (t.1, t.2.1))).map Prod.fst =
      ((x₁, y₁, a₁) :: tr').map (·.1) := by simp
  refine ⟨S, by simpa using hS1, hS2 ▸ h1, fun v => by rw [hS2, h2], ?_⟩
  -- chains of the groups
  have hL : [] ∉ S.map Seg.list := by simp [Seg.list]
  have hcyc : CycChain (fun u w => σ u = w) (S.map Seg.list).flatten := by
    have : segL S = (S.map Seg.list).flatten := rfl
    rw [← this, hS2]; exact h3
  obtain ⟨hg1, hg2⟩ := cycChain_groups hL hcyc
  intro u v huv
  rcases huv with ⟨s, hs, hp⟩ | ⟨s, t, hst, rfl, rfl⟩
  · have hsc : s.tl.IsChain (fun u w => σ u = w) := by
      have := hg1 s.list (List.mem_map_of_mem hs)
      simp only [Seg.list] at this
      exact this.tail
    refine ⟨rel_of_pair_infix (R := fun u w => σ u = w) hsc hp, ?_⟩
    rw [← hfst]
    exact hS3 s hs u (mem_of_pair_infix hp).1
  · have hinf : [s.list, t.list] <:+: (S.map Seg.list) ++ (S.map Seg.list).take 1 := by
      have := hst.map Seg.list
      simpa [List.map_take] using this
    have hr := rel_of_pair_infix hg2 hinf
    refine ⟨hr s.last (by rw [getLast?_seg_list]; rfl) t.x (by simp [Seg.list]), ?_⟩
    rw [← hfst]
    have hsS : s ∈ S := by
      have := (mem_of_pair_infix hst).1
      rcases List.mem_append.1 this with h | h
      · exact h
      · exact List.mem_of_mem_take h
    exact hS3 s hsS s.last (List.getLast_mem _)

end CKLOT
