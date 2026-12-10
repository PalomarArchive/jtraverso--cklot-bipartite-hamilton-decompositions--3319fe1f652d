/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipStar
public import CKLOTBipartite.BipCor4310

/-!
# §4.4.1 continued: labellings of `J*`, consistency, Proposition 4.4.1 (i), (ii)

The memoir writes the matching `J_{A↔B}` of a balanced exceptional system `J` as
`x₁x₂, …, x_{2s-1}x_{2s}` (inside `A`), `y₁y₂, …, y_{2s-1}y_{2s}` (inside `B`),
`x_{2s+1}y_{2s+1}, …, x_{s'}y_{s'}` (across), and sets `J* = {x₁y₁, …, x_{s'}y_{s'}}`.
This choice is a **labelling** `L : List (JSkel V)`: a list of couples (an `AA`-path and a
`BB`-path of `J`) and singles (an `AB`-path of `J`), see `IsJLabel`; `jstar L` is the ordered
list of fictive pairs `(xⱼ, yⱼ)`.

A cycle `D` of `G[A ∪ B] + J*` **consistent with `J*`** is presented (after a rotation and the
choice of orientation) as `x₁ y₁ W₁ x₂ y₂ W₂ ⋯ x_{s'} y_{s'} W_{s'}`, i.e. as a list `S` of
segments `⟨xⱼ, yⱼ, Wⱼ⟩` with `S.map Seg.pair = jstar L` (`D = segL S`). The fictive edges are the
pairs `xⱼyⱼ`; all other consecutive pairs (the multigraph positions not used by `J*`) must be
edges of `G` (`hR`, `hc`). `nfPair S` records these non-fictive pairs, so that the conclusion
also says that the new cycle uses only edges of `D − J*` and of `J` (needed for edge-disjointness).

* `prop_4_4_1_ii`: `D − J* + J` is a cycle on `V(D) ∪ V₀` containing `J` (label form).
* `prop_4_4_1_i`: path version (`P = U ++ x₁ y₁ W₁ ⋯`), same endpoints.
* `prop_4_4_1_cycle`: a cycle `P ++ Rest` containing a consistent path `P` (the form used by
  Proposition 4.4.2).
-/

@[expose] public section

namespace CKLOT

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-- The `J`-part of a block: a couple (`AA`-path `x IA x'`, `BB`-path `y IB y'`) or a single
(`AB`-path `x I y`). -/
inductive JSkel (V : Type*)
  | couple (x x' y y' : V) (IA IB : List V)
  | single (x y : V) (I : List V)

namespace JSkel

/-- The paths of `J` in the skeleton. -/
def paths : JSkel V → List (List V)
  | couple x x' y y' IA IB => [x :: (IA ++ [x']), y :: (IB ++ [y'])]
  | single x y I => [x :: (I ++ [y])]

/-- The fictive edges `xy`, `x'y'` (couple) or `xy` (single), oriented from `A` to `B`. -/
def fict : JSkel V → List (V × V)
  | couple x x' y y' _ _ => [(x, y), (x', y')]
  | single x y _ => [(x, y)]

/-- Interior vertices of the paths. -/
def inner : JSkel V → List V
  | couple _ _ _ _ IA IB => IA ++ IB
  | single _ _ I => I

/-- Endpoint conditions: `x, x' ∈ A`, `y, y' ∈ B`. -/
def Ends (A B : Finset V) : JSkel V → Prop
  | couple x x' y y' _ _ => x ∈ A ∧ x' ∈ A ∧ y ∈ B ∧ y' ∈ B
  | single x y _ => x ∈ A ∧ y ∈ B

end JSkel

/-- The ordered fictive matching `J* = (x₁y₁, …, x_{s'}y_{s'})`. -/
def jstar (L : List (JSkel V)) : List (V × V) := (L.map JSkel.fict).flatten

/-- All interior vertices. -/
def innerL (L : List (JSkel V)) : List V := (L.map JSkel.inner).flatten

/-- All vertices of all labelled paths. -/
def vertsL (L : List (JSkel V)) : List V := (L.map fun s => s.paths.flatten).flatten

theorem jstar_cons (s : JSkel V) (L : List (JSkel V)) : jstar (s :: L) = s.fict ++ jstar L := by
  simp [jstar]

/-- A labelling of the path system `J` (the choice of `x₁, …, y_{s'}` in §4.4.1). -/
structure IsJLabel (A B : Finset V) (J : Finset (List V)) (L : List (JSkel V)) : Prop where
  ends : ∀ s ∈ L, s.Ends A B
  nodup : (vertsL L).Nodup
  mem : ∀ p ∈ J, ∃ s ∈ L, ∃ q ∈ s.paths, p = q ∨ p = q.reverse
  sub : ∀ s ∈ L, ∀ q ∈ s.paths, q ∈ J ∨ q.reverse ∈ J

/-- A segment `x y W` of a cycle consistent with `J*` (`xy` fictive). -/
structure Seg (V : Type*) where
  x : V
  y : V
  W : List V
deriving DecidableEq

namespace Seg

/-- The fictive pair. -/
def pair (s : Seg V) : V × V := (s.x, s.y)

/-- The segment as a list. -/
def list (s : Seg V) : List V := s.x :: s.y :: s.W

/-- The non-fictive part `y W`. -/
def tl (s : Seg V) : List V := s.y :: s.W

/-- The last vertex. -/
def last (s : Seg V) : V := s.tl.getLast (List.cons_ne_nil _ _)

end Seg

/-- The cycle (or path part) `x₁ y₁ W₁ x₂ y₂ W₂ ⋯`. -/
def segL (S : List (Seg V)) : List V := (S.map Seg.list).flatten

/-- The non-fictive consecutive pairs of the cyclic list `segL S`. -/
def nfPair (S : List (Seg V)) (u v : V) : Prop :=
  (∃ s ∈ S, [u, v] <:+: s.tl) ∨ ∃ s t, [s, t] <:+: S ++ S.take 1 ∧ u = s.last ∧ v = t.x

theorem segL_append (S T : List (Seg V)) : segL (S ++ T) = segL S ++ segL T := by
  simp [segL]

theorem segL_head? (S : List (Seg V)) : (segL S).head? = S.head?.map Seg.x := by
  cases S <;> simp [segL, Seg.list]

namespace JBlock

/-- The skeleton of a block. -/
def skel : JBlock V → JSkel V
  | couple x x' y y' IA IB _ _ => .couple x x' y y' IA IB
  | single x y I _ => .single x y I

/-- The segments of a block. -/
def segs : JBlock V → List (Seg V)
  | couple x x' y y' _ _ W W' => [⟨x, y, W⟩, ⟨x', y', W'⟩]
  | single x y _ W => [⟨x, y, W⟩]

theorem jPaths_eq (b : JBlock V) : b.jPaths = b.skel.paths := by cases b <;> rfl

theorem inner_eq (b : JBlock V) : b.inner = b.skel.inner := by cases b <;> rfl

theorem dList_eq (b : JBlock V) : b.dList = segL b.segs := by
  cases b <;> simp [dList, segs, segL, Seg.list]

theorem segs_ne_nil (b : JBlock V) : b.segs ≠ [] := by cases b <;> simp [segs]

theorem head?_dList (b : JBlock V) : b.dList.head? = some b.first := by cases b <;> rfl

theorem getLast?_dList (b : JBlock V) : b.dList.getLast? = some b.last := by
  cases b with
  | couple x x' y y' IA IB W W' =>
    show (x :: y :: (W ++ x' :: y' :: W')).getLast? =
      some ((y' :: W').getLast (List.cons_ne_nil _ _))
    rw [← getLast?_cons_eq]
    have e : x :: y :: (W ++ x' :: y' :: W') = (x :: y :: (W ++ [x'])) ++ (y' :: W') := by simp
    rw [e, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  | single x y I W =>
    show (x :: y :: W).getLast? = some ((y :: W).getLast (List.cons_ne_nil _ _))
    rw [← getLast?_cons_eq]
    have e : x :: y :: W = [x] ++ (y :: W) := rfl
    rw [e, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]

theorem segs_head (b : JBlock V) : ∃ s, b.segs.head? = some s ∧ s.x = b.first := by
  cases b <;> exact ⟨_, rfl, rfl⟩

theorem segs_last (b : JBlock V) : ∃ s, b.segs.getLast? = some s ∧ s.last = b.last := by
  cases b <;> exact ⟨_, rfl, rfl⟩

theorem segs_rel {R : V → V → Prop} (b c : JBlock V)
    (h : ∀ x ∈ b.segs.getLast?, ∀ y ∈ c.segs.head?, R (Seg.last x) y.x) : R b.last c.first := by
  obtain ⟨s, hs, hs'⟩ := b.segs_last
  obtain ⟨t, ht, ht'⟩ := c.segs_head
  rw [← hs', ← ht']
  exact h s (by simp [hs]) t (by simp [ht])

theorem rchain_of_segs {R : V → V → Prop} (b : JBlock V) (h1 : ∀ s ∈ b.segs, s.tl.IsChain R)
    (h2 : b.segs.IsChain (fun s t => R s.last t.x)) : b.RChain R := by
  cases b with
  | couple x x' y y' IA IB W W' =>
    have hA : (y :: W).IsChain R := h1 ⟨x, y, W⟩ (by simp [segs])
    have hB : (y' :: W').IsChain R := h1 ⟨x', y', W'⟩ (by simp [segs])
    have h2' : ([⟨x, y, W⟩, ⟨x', y', W'⟩] : List (Seg V)).IsChain (fun s t => R s.last t.x) := h2
    have hl : R (Seg.last ⟨x, y, W⟩) x' := (List.isChain_cons_cons.1 h2').1
    refine ⟨?_, hB⟩
    show (y :: (W ++ [x'])).IsChain R
    have e : y :: (W ++ [x']) = (y :: W) ++ [x'] := rfl
    rw [e, List.isChain_append]
    refine ⟨hA, List.isChain_singleton _, ?_⟩
    intro a ha c hc
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
    subst hc
    rw [getLast?_cons_eq, Option.mem_def, Option.some.injEq] at ha
    subst ha
    exact hl
  | single x y I W => exact h1 ⟨x, y, W⟩ (by simp [segs])

end JBlock

theorem segL_flatten : ∀ bs : List (JBlock V),
    segL ((bs.map JBlock.segs).flatten) = (bs.map JBlock.dList).flatten
  | [] => rfl
  | b :: bs => by
    simp only [List.map_cons, List.flatten_cons, segL_append, segL_flatten bs, JBlock.dList_eq]

theorem innerL_map_skel : ∀ bs : List (JBlock V),
    innerL (bs.map JBlock.skel) = (bs.map JBlock.inner).flatten
  | [] => rfl
  | b :: bs => by
    have ih := innerL_map_skel bs
    simp only [innerL, List.map_cons, List.flatten_cons] at ih ⊢
    rw [ih, JBlock.inner_eq]

/-- Splitting a consistent presentation into blocks. -/
theorem exists_blocks : ∀ (L : List (JSkel V)) (S : List (Seg V)), S.map Seg.pair = jstar L →
    ∃ bs : List (JBlock V), bs.map JBlock.skel = L ∧ (bs.map JBlock.segs).flatten = S
  | [], S, h => by
    simp only [jstar, List.map_nil, List.flatten_nil, List.map_eq_nil_iff] at h
    exact ⟨[], rfl, by simp [h]⟩
  | .couple x x' y y' IA IB :: L', S, h => by
    rw [jstar_cons] at h
    rcases S with _ | ⟨⟨a, b, W⟩, _ | ⟨⟨a', b', W'⟩, S'⟩⟩
    · simp [JSkel.fict] at h
    · simp [JSkel.fict, Seg.pair] at h
    · simp only [List.map_cons, Seg.pair, JSkel.fict, List.cons_append, List.nil_append,
        List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨ha, hb⟩, ⟨ha', hb'⟩, h'⟩ := h
      obtain ⟨bs, h1, h2⟩ := exists_blocks L' S' h'
      exact ⟨.couple x x' y y' IA IB W W' :: bs, by simp [h1, JBlock.skel],
        by simp [h2, JBlock.segs, ha, hb, ha', hb']⟩
  | .single x y I :: L', S, h => by
    rw [jstar_cons] at h
    rcases S with _ | ⟨⟨a, b, W⟩, S'⟩
    · simp [JSkel.fict] at h
    · simp only [List.map_cons, Seg.pair, JSkel.fict, List.cons_append, List.nil_append,
        List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨ha, hb⟩, h'⟩ := h
      obtain ⟨bs, h1, h2⟩ := exists_blocks L' S' h'
      exact ⟨.single x y I W :: bs, by simp [h1, JBlock.skel], by simp [h2, JBlock.segs, ha, hb]⟩

/-! ### Chains over groups -/

theorem cycChain_groups {α : Type*} {Rr : α → α → Prop} {L : List (List α)} (hL : [] ∉ L)
    (h : CycChain Rr L.flatten) : (∀ l ∈ L, l.IsChain Rr) ∧
      CycChain (fun l₁ l₂ => ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, Rr x y) L := by
  cases L with
  | nil => exact ⟨by simp, by simp [CycChain]⟩
  | cons l₀ L' =>
    cases l₀ with
    | nil => simp at hL
    | cons a t =>
      have e : ((a :: t) :: L').flatten ++ ((a :: t) :: L').flatten.take 1 =
          (((a :: t) :: L') ++ [[a]]).flatten := by simp
      unfold CycChain at h
      rw [e] at h
      have hL' : [] ∉ ((a :: t) :: L') ++ [[a]] := by
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨hL, by simp⟩
      obtain ⟨h1, h2⟩ := (List.isChain_flatten hL').1 h
      refine ⟨fun l hl => h1 l (List.mem_append_left _ hl), ?_⟩
      unfold CycChain
      have e2 : ((a :: t) :: L').take 1 = [a :: t] := by simp
      rw [e2]
      rw [List.isChain_append] at h2 ⊢
      refine ⟨h2.1, List.isChain_singleton _, ?_⟩
      intro l hl m hm x hx y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hm
      subst hm
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact h2.2.2 l hl [a] (by simp) x hx a (by simp)

theorem flatten_map_head?_congr {ι α : Type*} {f g : ι → List α}
    (h : ∀ b, (f b).head? = (g b).head?) :
    ∀ bs : List ι, (bs.map f).flatten.head? = (bs.map g).flatten.head?
  | [] => rfl
  | b :: bs => by
    simp only [List.map_cons, List.flatten_cons, List.head?_append, h b,
      flatten_map_head?_congr h bs]

theorem flatten_map_getLast?_congr {ι α : Type*} {f g : ι → List α}
    (h : ∀ b, (f b).getLast? = (g b).getLast?) :
    ∀ bs : List ι, (bs.map f).flatten.getLast? = (bs.map g).flatten.getLast?
  | [] => rfl
  | b :: bs => by
    simp only [List.map_cons, List.flatten_cons, List.getLast?_append, h b,
      flatten_map_getLast?_congr h bs]

/-- A chain closed by a path `z₂ ⋯ z₁` back to its start is a cyclic chain. -/
theorem cycChain_of_path_rest {α : Type*} {Rr : α → α → Prop} {P Rest : List α} {z₁ z₂ : α}
    (hP : P.IsChain Rr) (h1 : P.head? = some z₁) (h2 : P.getLast? = some z₂)
    (hRest : (z₂ :: (Rest ++ [z₁])).IsChain Rr) : CycChain Rr (P ++ Rest) := by
  obtain ⟨t, rfl⟩ : ∃ t, P = z₁ :: t := by
    cases P with
    | nil => simp at h1
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at h1
      exact ⟨t, by rw [h1]⟩
  unfold CycChain
  have e : (z₁ :: t) ++ Rest ++ ((z₁ :: t) ++ Rest).take 1 = (z₁ :: t) ++ (Rest ++ [z₁]) := by
    simp
  rw [e, List.isChain_append]
  refine ⟨hP, (List.isChain_cons.1 hRest).2, ?_⟩
  intro x hx y hy
  rw [h2, Option.mem_def, Option.some.injEq] at hx
  subst hx
  exact (List.isChain_cons.1 hRest).1 y hy

/-! ### Proposition 4.4.1 -/

/-- The relation of `D − J* + J`: `R`-edges (either direction) or edges of `J`. -/
theorem rel_of_block_rel {A B : Finset V} {J : Finset (List V)} {L : List (JSkel V)}
    (hL : IsJLabel A B J L) {bs : List (JBlock V)} (h1 : bs.map JBlock.skel = L)
    {R : V → V → Prop} {u v : V}
    (h : R u v ∨ R v u ∨ ∃ b ∈ bs, ∃ p ∈ b.jPaths, [u, v] <:+: p ∨ [v, u] <:+: p) :
    R u v ∨ R v u ∨ psAdj J u v := by
  rcases h with h | h | ⟨b, hb, p, hp, hpp⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ?_)
    rw [JBlock.jPaths_eq] at hp
    have hsk : b.skel ∈ L := h1 ▸ List.mem_map_of_mem hb
    rcases hL.sub _ hsk p hp with hJ | hJ
    · exact ⟨p, hJ, hpp⟩
    · refine ⟨p.reverse, hJ, ?_⟩
      rcases hpp with h' | h'
      · exact Or.inr (pair_infix_reverse (l := p.reverse) (by rw [List.reverse_reverse]; exact h'))
      · exact Or.inl (pair_infix_reverse (l := p.reverse) (by rw [List.reverse_reverse]; exact h'))

theorem jpaths_infix_of_label {A B : Finset V} {J : Finset (List V)} {L : List (JSkel V)}
    (hL : IsJLabel A B J L) {bs : List (JBlock V)} (h1 : bs.map JBlock.skel = L) {D : List V}
    (h : ∀ b ∈ bs, ∀ p ∈ b.jPaths, p <:+: D) : ∀ p ∈ J, p <:+: D ∨ p.reverse <:+: D := by
  intro p hp
  obtain ⟨s, hs, q, hq, hpq⟩ := hL.mem p hp
  rw [← h1] at hs
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hs
  rw [← JBlock.jPaths_eq] at hq
  have := h b hb q hq
  rcases hpq with rfl | rfl
  · exact Or.inl this
  · exact Or.inr (by rwa [List.reverse_reverse])

/-- **Proposition 4.4.1 (ii)** (labelled form). `D = segL S` is a cycle of `R + J*` consistent
with `J* = jstar L`; then `D − J* + J` is a cycle on `V(D) ∪ inner(J)` whose edges are
non-fictive edges of `D` or edges of `J`, and which contains every path of `J`. -/
theorem prop_4_4_1_ii {A B : Finset V} {J : Finset (List V)} {L : List (JSkel V)}
    (hL : IsJLabel A B J L) {R : V → V → Prop} {S : List (Seg V)}
    (hS : S.map Seg.pair = jstar L) (hnd : (segL S ++ innerL L).Nodup)
    (hR : ∀ s ∈ S, s.tl.IsChain R) (hc : CycChain (fun s t => R s.last t.x) S) :
    ∃ D' : List V, D'.Nodup ∧ (∀ v, v ∈ D' ↔ v ∈ segL S ∨ v ∈ innerL L) ∧
      CycChain (fun u v => (R u v ∧ nfPair S u v) ∨ (R v u ∧ nfPair S v u) ∨ psAdj J u v) D' ∧
      ∀ p ∈ J, p <:+: D' ∨ p.reverse <:+: D' := by
  set R' : V → V → Prop := fun u v => R u v ∧ nfPair S u v with hR'def
  have hR' : ∀ s ∈ S, s.tl.IsChain R' := fun s hs =>
    chain_of_pairs fun u v h => ⟨rel_of_pair_infix (hR s hs) h, Or.inl ⟨s, hs, h⟩⟩
  have hc' : CycChain (fun s t => R' s.last t.x) S := by
    unfold CycChain at hc ⊢
    exact chain_of_pairs fun s t h =>
      ⟨rel_of_pair_infix (R := fun s t : Seg V => R s.last t.x) hc h, Or.inr ⟨s, t, h, rfl, rfl⟩⟩
  obtain ⟨bs, h1, h2⟩ := exists_blocks L S hS
  have hsegs : ∀ b ∈ bs, ∀ s ∈ b.segs, s ∈ S := fun b hb s hs =>
    h2 ▸ List.mem_flatten.2 ⟨_, List.mem_map_of_mem hb, hs⟩
  have hgrp : [] ∉ bs.map JBlock.segs := by
    intro h
    obtain ⟨b, _, hb⟩ := List.mem_map.1 h
    exact b.segs_ne_nil hb
  rw [← h2] at hc'
  obtain ⟨hg1, hg2⟩ := cycChain_groups hgrp hc'
  have hRch : ∀ b ∈ bs, b.RChain R' := fun b hb =>
    b.rchain_of_segs (fun s hs => hR' s (hsegs b hb s hs)) (hg1 _ (List.mem_map_of_mem hb))
  have hbd : CycChain (fun b c : JBlock V => R' b.last c.first) bs := by
    unfold CycChain at hg2 ⊢
    rw [← List.map_take, ← List.map_append, List.isChain_map] at hg2
    exact hg2.imp fun b c h => JBlock.segs_rel b c h
  have hnd' := hnd
  rw [← h2, segL_flatten, ← h1, innerL_map_skel] at hnd'
  obtain ⟨n1, n2, n3, n4⟩ := prop_4_4_1 bs hnd' hRch hbd
  refine ⟨_, n1, fun v => by rw [n2, ← h2, segL_flatten, ← h1, innerL_map_skel], ?_,
    jpaths_infix_of_label hL h1 n4⟩
  unfold CycChain at n3 ⊢
  exact n3.imp fun u v h => rel_of_block_rel hL h1 h

/-- **Proposition 4.4.1 (i)** (labelled form). A path `P = U ++ segL S` of `R + J*` consistent
with `J*`: `P − J* + J` is a path on `V(P) ∪ inner(J)` with the same endpoints, with edges in
`R` or `J`, containing every path of `J`. -/
theorem prop_4_4_1_i {A B : Finset V} {J : Finset (List V)} {L : List (JSkel V)}
    (hL : IsJLabel A B J L) {R : V → V → Prop} {S : List (Seg V)} (U : List V)
    (hS : S.map Seg.pair = jstar L)
    (hU : (U ++ (S.head?.map Seg.x).toList).IsChain R)
    (hR : ∀ s ∈ S, s.tl.IsChain R) (hc : S.IsChain (fun s t => R s.last t.x)) :
    ∃ P' : List V, P'.Perm (U ++ segL S ++ innerL L) ∧
      P'.head? = (U ++ segL S).head? ∧ P'.getLast? = (U ++ segL S).getLast? ∧
      P'.IsChain (fun u v => R u v ∨ R v u ∨ psAdj J u v) ∧
      ∀ p ∈ J, p <:+: P' ∨ p.reverse <:+: P' := by
  obtain ⟨bs, h1, h2⟩ := exists_blocks L S hS
  have hsegs : ∀ b ∈ bs, ∀ s ∈ b.segs, s ∈ S := fun b hb s hs =>
    h2 ▸ List.mem_flatten.2 ⟨_, List.mem_map_of_mem hb, hs⟩
  have hgrp : [] ∉ bs.map JBlock.segs := by
    intro h
    obtain ⟨b, _, hb⟩ := List.mem_map.1 h
    exact b.segs_ne_nil hb
  have hc2 := hc
  rw [← h2] at hc2
  obtain ⟨hg1, hg2⟩ := (List.isChain_flatten hgrp).1 hc2
  have hRch : ∀ b ∈ bs, b.RChain R := fun b hb =>
    b.rchain_of_segs (fun s hs => hR s (hsegs b hb s hs)) (hg1 _ (List.mem_map_of_mem hb))
  rw [List.isChain_map] at hg2
  have hbd : bs.IsChain (fun b c : JBlock V => R b.last c.first) :=
    hg2.imp fun b c h => JBlock.segs_rel b c h
  have hperm := perm_flatten_map JBlock.dList JBlock.dList' JBlock.inner JBlock.perm_dList' bs
  have hsegL : segL S = (bs.map JBlock.dList).flatten := by rw [← h2, segL_flatten]
  have hinn : innerL L = (bs.map JBlock.inner).flatten := by rw [← h1, innerL_map_skel]
  have hhead := flatten_map_head?_congr (f := JBlock.dList') (g := JBlock.dList)
    (fun b => by rw [JBlock.head?_dList', JBlock.head?_dList]) bs
  have hlast := flatten_map_getLast?_congr (f := JBlock.dList') (g := JBlock.dList)
    (fun b => by rw [JBlock.getLast?_dList', JBlock.getLast?_dList]) bs
  -- the chain of `flatten dList'`
  have hne : [] ∉ bs.map JBlock.dList' := by
    intro h
    obtain ⟨b, _, hb⟩ := List.mem_map.1 h
    exact b.dList'_ne_nil hb
  have hch : ((bs.map JBlock.dList').flatten).IsChain
      (fun u v => R u v ∨ R v u ∨ psAdj J u v) := by
    refine (List.isChain_flatten hne).2 ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl
      refine chain_of_pairs fun u v h => ?_
      rcases b.pair_dList' (hRch b hb) h with h | h | ⟨p, hp, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact rel_of_block_rel hL h1 (Or.inr (Or.inr ⟨b, hb, p, hp, h⟩))
    · rw [List.isChain_map]
      refine hbd.imp fun b c h x hx y hy => ?_
      rw [JBlock.getLast?_dList', Option.mem_def, Option.some.injEq] at hx
      rw [JBlock.head?_dList', Option.mem_def, Option.some.injEq] at hy
      subst hx; subst hy
      exact Or.inl h
  refine ⟨U ++ (bs.map JBlock.dList').flatten, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsegL, hinn, List.append_assoc]
    exact hperm.append_left U
  · rw [hsegL, List.head?_append, List.head?_append, hhead]
  · rw [hsegL, List.getLast?_append, List.getLast?_append, hlast]
  · rw [List.isChain_append]
    have hU' := List.isChain_append.1 hU
    refine ⟨hU'.1.imp fun a b h => Or.inl h, hch, ?_⟩
    intro x hx y hy
    rw [hhead, ← hsegL, segL_head?] at hy
    refine Or.inl (hU'.2.2 x hx y ?_)
    cases hS0 : S.head? with
    | none => rw [hS0] at hy; simp at hy
    | some s => rw [hS0] at hy; simpa using hy
  · refine jpaths_infix_of_label hL h1 fun b hb p hp => ?_
    exact ((b.jPath_infix p hp).trans (List.infix_of_mem_flatten (List.mem_map_of_mem hb))).trans
      ⟨U, [], by simp⟩

/-- A cycle `P ++ Rest` of `R + J*` that contains a path `P = U ++ segL S` consistent with `J*`
(the form in which Proposition 4.4.2 is used): `(P − J* + J) ++ Rest` is a cycle on
`V(P) ∪ Rest ∪ inner(J)` with edges in `R` or `J`, containing every path of `J`. -/
theorem prop_4_4_1_cycle {A B : Finset V} {J : Finset (List V)} {L : List (JSkel V)}
    (hL : IsJLabel A B J L) {R : V → V → Prop} {S : List (Seg V)} (U Rest : List V)
    (hS : S.map Seg.pair = jstar L) (hne : U ++ segL S ≠ [])
    (hU : (U ++ (S.head?.map Seg.x).toList).IsChain R)
    (hR : ∀ s ∈ S, s.tl.IsChain R) (hc : S.IsChain (fun s t => R s.last t.x))
    (hRest : ∀ z₁ ∈ (U ++ segL S).head?, ∀ z₂ ∈ (U ++ segL S).getLast?,
      (z₂ :: (Rest ++ [z₁])).IsChain R) :
    ∃ C' : List V, C'.Perm (U ++ segL S ++ Rest ++ innerL L) ∧
      CycChain (fun u v => R u v ∨ R v u ∨ psAdj J u v) C' ∧
      ∀ p ∈ J, p <:+: C' ∨ p.reverse <:+: C' := by
  obtain ⟨P', hp, hh, hl, hch, hJ⟩ := prop_4_4_1_i hL U hS hU hR hc
  obtain ⟨z₁, hz₁⟩ : ∃ z, (U ++ segL S).head? = some z := by
    cases h : U ++ segL S with
    | nil => exact absurd h hne
    | cons a t => exact ⟨a, rfl⟩
  obtain ⟨z₂, hz₂⟩ : ∃ z, (U ++ segL S).getLast? = some z := by
    cases h : (U ++ segL S).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 h) hne
    | some a => exact ⟨a, rfl⟩
  refine ⟨P' ++ Rest, ?_, ?_, ?_⟩
  · refine (hp.append_right Rest).trans ?_
    rw [List.append_assoc, List.append_assoc (U ++ segL S)]
    exact List.perm_append_comm.append_left _
  · refine cycChain_of_path_rest hch (hh.trans hz₁) (hl.trans hz₂) ?_
    exact (hRest z₁ (by simp [hz₁]) z₂ (by simp [hz₂])).imp fun a b h => Or.inl h
  · intro p hpJ
    rcases hJ p hpJ with h | h
    · exact Or.inl (h.trans ⟨[], Rest, by simp⟩)
    · exact Or.inr (h.trans ⟨[], Rest, by simp⟩)

end CKLOT
