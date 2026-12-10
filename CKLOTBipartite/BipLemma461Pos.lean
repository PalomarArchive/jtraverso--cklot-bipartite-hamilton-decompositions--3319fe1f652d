/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipLemma461Aux
public import CKLOTBipartite.BipGroupSys

/-!
# Positions on the cycles `C_j` indexed by `Fin (n + 1)` (proof of Lemma 4.6.1)

Lemma 5.4.1 (`exists_gen_cyclic_hamilton`) works with `Fin (n + 1)` clusters, the cycles `C_j` of
Lemma 5.5.2 with `Fin (2K)` positions. With `hn : n + 1 = 2K`:

* `labN hn j t` (label of position `t`), `clN hn Acl Bcl j t` (its cluster), `posL hn j l` (the
  position of the label `l`), `posN` (the position of a vertex), `grpN` (the arcs of a relation
  along `C_j`), `MsN hn j τ` (positions at distance `≤ 1` from the clusters `A_{i₁}, A_{i₂},
  B_{i₃}, B_{i₄}` of `τ`);
* `card_filter_MsN_le`: a position lies in `MsN hn j τ` for at most `12 K³ c` pairs `(τ, w)`;
* the degree facts of a cluster towards the next one (`deg_next_R`, `deg_next_res`) and the
  previous one (`deg_prev_R`, `deg_prev_res`).
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {X : Type*} [Fintype X] [DecidableEq X] {K n : ℕ}

/-- The label of position `t` of `C_j`. -/
def labN (hn : n + 1 = 2 * K) (j : ℕ) (t : Fin (n + 1)) : Fin K ⊕ Fin K :=
  cycLab K j (Fin.cast hn t)

/-- The cluster at position `t` of `C_j`. -/
def clN (hn : n + 1 = 2 * K) (Acl Bcl : Fin K → Finset X) (j : ℕ) (t : Fin (n + 1)) : Finset X :=
  Sum.elim Acl Bcl (labN hn j t)

/-- The position of the label `l` on `C_j`. -/
noncomputable def posL (hn : n + 1 = 2 * K) (j : ℕ) (l : Fin K ⊕ Fin K) : Fin (n + 1) :=
  Fin.cast hn.symm (Classical.choose (cycLab_surjective K j l))

/-- The position of (the cluster of) a vertex. -/
noncomputable def posN (hn : n + 1 = 2 * K) (Acl Bcl : Fin K → Finset X) (j : ℕ) (v : X) :
    Fin (n + 1) :=
  if h : ∃ t, v ∈ clN hn Acl Bcl j t then Classical.choose h else 0

/-- The arcs of `R` along `C_j`. -/
def grpN (hn : n + 1 = 2 * K) (Acl Bcl : Fin K → Finset X) (j : ℕ) (R : X → X → Prop)
    (u w : X) : Prop :=
  R u w ∧ ∃ t, u ∈ clN hn Acl Bcl j t ∧ w ∈ clN hn Acl Bcl j (finRotate (n + 1) t)

/-- `t` is at distance `≤ 1` from `t'`. -/
def nearR (t t' : Fin (n + 1)) : Prop :=
  t = t' ∨ t = finRotate (n + 1) t' ∨ finRotate (n + 1) t = t'

/-- The four cluster labels of `τ = (i₁, i₂, i₃, i₄)`. -/
def quadLabs (τ : Fin K × Fin K × Fin K × Fin K) : List (Fin K ⊕ Fin K) :=
  [Sum.inl τ.1, Sum.inl τ.2.1, Sum.inr τ.2.2.1, Sum.inr τ.2.2.2]

/-- Positions near the clusters of `τ`. -/
noncomputable def MsN (hn : n + 1 = 2 * K) (j : ℕ) (τ : Fin K × Fin K × Fin K × Fin K) :
    Finset (Fin (n + 1)) :=
  univ.filter fun t => ∃ l ∈ quadLabs τ, nearR t (posL hn j l)

section

variable (hn : n + 1 = 2 * K)

omit [Fintype X] [DecidableEq X] in
theorem labN_posL (j : ℕ) (l : Fin K ⊕ Fin K) : labN hn j (posL hn j l) = l := by
  unfold labN posL
  simp only [Fin.cast_cast, Fin.cast_eq_self]
  exact Classical.choose_spec (cycLab_surjective K j l)

omit [Fintype X] [DecidableEq X] in
theorem labN_rot (j : ℕ) (t : Fin (n + 1)) :
    labN hn j (finRotate (n + 1) t) = cycLab K j (finRotate (2 * K) (Fin.cast hn t)) := by
  unfold labN
  rw [cast_finRotate]

omit [Fintype X] [DecidableEq X] in
theorem labN_injective (j : ℕ) : Function.Injective (labN hn j) := by
  intro t t' h
  have := cycLab_injective K j h
  exact Fin.cast_injective hn this

omit [Fintype X] [DecidableEq X] in
theorem posL_labN (j : ℕ) (t : Fin (n + 1)) : posL hn j (labN hn j t) = t :=
  labN_injective hn j (labN_posL hn j _)

omit [Fintype X] [DecidableEq X] in
theorem isInl_iff_not_isInr (l : Fin K ⊕ Fin K) : (∃ a, l = Sum.inl a) ↔ ¬ ∃ b, l = Sum.inr b := by
  rcases l with a | b <;> simp

omit [Fintype X] [DecidableEq X] in
/-- Sides alternate along `C_j`. -/
theorem side_rot (j : ℕ) (t : Fin (n + 1)) :
    (∃ a, labN hn j (finRotate (n + 1) t) = Sum.inl a) ↔ ¬ ∃ a, labN hn j t = Sum.inl a := by
  rw [labN_rot, isInl_iff_not_isInr]
  have := cycLab_succ_side (K := K) (j := j) (Fin.cast hn t)
  unfold labN
  rw [this]

variable {Acl Bcl : Fin K → Finset X}
variable (hAA : Pairwise fun i j => Disjoint (Acl i) (Acl j))
  (hBB : Pairwise fun i j => Disjoint (Bcl i) (Bcl j)) (hAB : ∀ i j, Disjoint (Acl i) (Bcl j))
include hAA hBB hAB

omit [Fintype X] in
theorem clN_unique {j : ℕ} {v : X} {t t' : Fin (n + 1)} (h : v ∈ clN hn Acl Bcl j t)
    (h' : v ∈ clN hn Acl Bcl j t') : t = t' :=
  labN_injective hn j (label_unique hAA hBB hAB h h')

omit [Fintype X] in
theorem clN_disjoint (j : ℕ) :
    Pairwise fun t t' => Disjoint (clN hn Acl Bcl j t) (clN hn Acl Bcl j t') := by
  intro t t' hne
  exact disjoint_left.2 fun v h h' => hne (clN_unique hn hAA hBB hAB h h')

omit hAA hBB hAB in
omit [Fintype X] in
theorem mem_clN_posL {j : ℕ} {l : Fin K ⊕ Fin K} {v : X} :
    v ∈ clN hn Acl Bcl j (posL hn j l) ↔ v ∈ Sum.elim Acl Bcl l := by
  unfold clN; rw [labN_posL]

omit hAA hBB hAB in
omit [Fintype X] in
theorem exists_clN {j : ℕ} {v : X} (hv : (∃ a, v ∈ Acl a) ∨ ∃ b, v ∈ Bcl b) :
    ∃ t, v ∈ clN hn Acl Bcl j t := by
  rcases hv with ⟨a, ha⟩ | ⟨b, hb⟩
  · exact ⟨posL hn j (Sum.inl a), (mem_clN_posL hn).2 ha⟩
  · exact ⟨posL hn j (Sum.inr b), (mem_clN_posL hn).2 hb⟩

omit hAA hBB hAB in
omit [Fintype X] in
theorem mem_clN_posN {j : ℕ} {v : X} (hv : (∃ a, v ∈ Acl a) ∨ ∃ b, v ∈ Bcl b) :
    v ∈ clN hn Acl Bcl j (posN hn Acl Bcl j v) := by
  have h := exists_clN hn (j := j) hv
  unfold posN
  rw [dif_pos h]
  exact Classical.choose_spec h

omit [Fintype X] in
theorem posN_eq {j : ℕ} {v : X} {t : Fin (n + 1)} (hv : v ∈ clN hn Acl Bcl j t) :
    posN hn Acl Bcl j v = t := by
  have h : ∃ t, v ∈ clN hn Acl Bcl j t := ⟨t, hv⟩
  unfold posN
  rw [dif_pos h]
  exact clN_unique hn hAA hBB hAB (Classical.choose_spec h) hv

omit [Fintype X] in
/-- `grpN` arcs are `grpRel` arcs. -/
theorem grpRel_of_grpN {j : ℕ} {R : X → X → Prop} {u w : X} (h : grpN hn Acl Bcl j R u w) :
    grpRel K j Acl Bcl R u w := by
  obtain ⟨hR, t, h1, h2⟩ := h
  refine ⟨hR, Fin.cast hn t, h1, ?_⟩
  unfold clN at h2
  rw [labN_rot] at h2
  exact h2

omit [Fintype X] in
/-- Membership of a vertex of `A_a` in a cluster of `C_j` decides its label. -/
theorem side_of_mem {j : ℕ} {v : X} {t : Fin (n + 1)} (hv : v ∈ clN hn Acl Bcl j t) :
    ((∃ a, v ∈ Acl a) ↔ ∃ a, labN hn j t = Sum.inl a) := by
  unfold clN at hv
  constructor
  · rintro ⟨a, ha⟩
    rcases e : labN hn j t with a' | b
    · exact ⟨a', rfl⟩
    · rw [e] at hv
      exact absurd hv (disjoint_left.1 (hAB a b) ha)
  · rintro ⟨a, ha⟩
    rw [ha] at hv
    exact ⟨a, hv⟩

omit [Fintype X] in
theorem side_of_mem' {j : ℕ} {v : X} {t : Fin (n + 1)} (hv : v ∈ clN hn Acl Bcl j t) :
    ((∃ b, v ∈ Bcl b) ↔ ¬ ∃ a, labN hn j t = Sum.inl a) := by
  rw [← side_of_mem hn hAA hBB hAB hv]
  constructor
  · rintro ⟨b, hb⟩ ⟨a, ha⟩
    exact disjoint_left.1 (hAB a b) ha hb
  · intro h
    unfold clN at hv
    rcases e : labN hn j t with a | b
    · rw [e] at hv; exact absurd ⟨a, hv⟩ h
    · rw [e] at hv; exact ⟨b, hv⟩

/-! ### Degrees towards the next and the previous cluster -/

omit hAA hBB hAB in
omit [Fintype X] in
/-- Opposite labels. -/
theorem opp_labels {l l' : Fin K ⊕ Fin K} (h : (∃ a, l' = Sum.inl a) ↔ ¬ ∃ a, l = Sum.inl a) :
    (∃ a b, l = Sum.inl a ∧ l' = Sum.inr b) ∨ (∃ a b, l = Sum.inr b ∧ l' = Sum.inl a) := by
  rcases l with a | b <;> rcases l' with a' | b'
  · simp at h
  · exact Or.inl ⟨a, b', rfl, rfl⟩
  · exact Or.inr ⟨a', b, rfl, rfl⟩
  · simp at h

/-- Degrees of `R` and of a reserve between opposite clusters. -/
theorem deg_opp {R : X → X → Prop} (hRs : ∀ u w, R u w → R w u) {δ r : ℕ}
    (hδA : ∀ a b, ∀ u ∈ Acl a, δ ≤ #((Bcl b).filter (R u ·)))
    (hδB : ∀ a b, ∀ w ∈ Bcl b, δ ≤ #((Acl a).filter (R · w)))
    {E : Fin K → Fin K → Finset (X × X)} (hE : ∀ a b, ∀ p ∈ E a b, p.1 ∈ Acl a ∧ p.2 ∈ Bcl b)
    (hU : ∀ a b, ∀ u ∈ Acl a, #((E a b).filter (·.1 = u)) = r)
    (hW : ∀ a b, ∀ w ∈ Bcl b, #((E a b).filter (·.2 = w)) = r)
    {l l' : Fin K ⊕ Fin K}
    (h : (∃ a b, l = Sum.inl a ∧ l' = Sum.inr b) ∨ (∃ a b, l = Sum.inr b ∧ l' = Sum.inl a))
    {x : X} (hx : x ∈ Sum.elim Acl Bcl l) :
    δ ≤ #((Sum.elim Acl Bcl l').filter (R x ·)) ∧
      #((Sum.elim Acl Bcl l').filter (resRel E x ·)) = r := by
  rcases h with ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩
  · simp only [Sum.elim_inl, Sum.elim_inr] at hx ⊢
    exact ⟨hδA a b x hx, card_resRel_A hAA hBB hAB hE hU b hx⟩
  · simp only [Sum.elim_inl, Sum.elim_inr] at hx ⊢
    refine ⟨?_, card_resRel_B hAA hBB hAB hE hW a hx⟩
    have := hδB a b x hx
    rwa [filter_congr (p := (R · x)) (q := (R x ·)) (fun w _ => ⟨hRs w x, hRs x w⟩)] at this

end

/-! ### Counting the `τ` near a position -/

theorem card_filter_MsN_le (hn : n + 1 = 2 * K) (j : ℕ) {c : ℕ} (t : Fin (n + 1)) :
    #(univ.filter fun s : (Fin K × Fin K × Fin K × Fin K) × Fin c => t ∈ MsN hn j s.1) ≤
      12 * K ^ 3 * c := by
  set near : Finset (Fin (n + 1)) := {t, (finRotate (n + 1)).symm t, finRotate (n + 1) t}
  have hnear : #near ≤ 3 := by
    refine (card_insert_le _ _).trans ?_
    have := card_insert_le ((finRotate (n + 1)).symm t) {finRotate (n + 1) t}
    rw [card_singleton] at this
    omega
  set SA : Finset (Fin K) := univ.filter fun a => posL hn j (Sum.inl a) ∈ near
  set SB : Finset (Fin K) := univ.filter fun b => posL hn j (Sum.inr b) ∈ near
  have hSA : #SA ≤ 3 := by
    refine le_trans (card_le_card_of_injOn (fun a => posL hn j (Sum.inl a)) ?_ ?_) hnear
    · intro a ha; exact (mem_filter.1 ha).2
    · intro a _ a' _ h
      have := congrArg (labN hn j) h
      simp only [labN_posL, Sum.inl.injEq] at this
      exact this
  have hSB : #SB ≤ 3 := by
    refine le_trans (card_le_card_of_injOn (fun b => posL hn j (Sum.inr b)) ?_ ?_) hnear
    · intro b hb; exact (mem_filter.1 hb).2
    · intro b _ b' _ h
      have := congrArg (labN hn j) h
      simp only [labN_posL, Sum.inr.injEq] at this
      exact this
  have hmem : ∀ t', nearR t t' → t' ∈ near := by
    rintro t' (rfl | rfl | h)
    · simp [near]
    · simp [near]
    · rw [← h]; simp [near]
  have hsub : (univ.filter fun s : (Fin K × Fin K × Fin K × Fin K) × Fin c => t ∈ MsN hn j s.1) ⊆
      univ.filter fun s : (Fin K × Fin K × Fin K × Fin K) × Fin c =>
        s.1.1 ∈ SA ∨ s.1.2.1 ∈ SA ∨ s.1.2.2.1 ∈ SB ∨ s.1.2.2.2 ∈ SB := by
    intro s hs
    simp only [MsN, mem_filter, mem_univ, true_and] at hs ⊢
    obtain ⟨l, hl, hnr⟩ := hs
    have := hmem _ hnr
    simp only [quadLabs, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact Or.inl (mem_filter.2 ⟨mem_univ _, this⟩)
    · exact Or.inr (Or.inl (mem_filter.2 ⟨mem_univ _, this⟩))
    · exact Or.inr (Or.inr (Or.inl (mem_filter.2 ⟨mem_univ _, this⟩)))
    · exact Or.inr (Or.inr (Or.inr (mem_filter.2 ⟨mem_univ _, this⟩)))
  refine (card_le_card hsub).trans ((card_filter_quad_le SA SB).trans ?_)
  have : 2 * #SA + 2 * #SB ≤ 12 := by omega
  calc (2 * #SA + 2 * #SB) * (K ^ 3 * c) ≤ 12 * (K ^ 3 * c) := Nat.mul_le_mul_right _ this
    _ = 12 * K ^ 3 * c := by ring

end CKLOT
