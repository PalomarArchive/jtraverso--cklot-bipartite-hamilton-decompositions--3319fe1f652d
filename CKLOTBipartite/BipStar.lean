/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipLemma4210

/-!
# §4.4.1: the fictive matching `J*` and Proposition 4.4.1

Let `J` be a balanced exceptional system. Its paths have endpoints in `A ∪ B`; by (BES3) there
are as many `AA`-paths as `BB`-paths, so they can be grouped into *couples*
(`x ⋯ x'` with `x, x' ∈ A`, `y ⋯ y'` with `y, y' ∈ B`), while each `AB`-path `x ⋯ y` is *single*.
`J*` consists of the fictive edges `xy`, `x'y'` of every couple and `xy` of every single.

A cycle `D` of `G[A ∪ B] + J*` consistent with `J*` (it traverses `x₁, y₁, x₂, y₂, …` in this
order, with all fictive edges) is, after a rotation, the concatenation of the *blocks*
`x y W x' y' W'` (couple) and `x y W` (single), where `W`, `W'` are the segments of `D` that follow
`y`, `y'`. All consecutive pairs inside a block, other than the fictive ones `xy`, `x'y'`, and all
pairs between consecutive blocks are edges of `G` (hypotheses `RChain` and `hbd`).

**Proposition 4.4.1 (ii)** (`prop_4_4_1`): replacing every block by
`(x ⋯ x') W⁻¹ (y ⋯ y') W'` (couple; the memoir's `x₁x₂P^c y₁y₂`) or `(x ⋯ y) W` (single) gives a
cyclic list `D − J* + J` that is a Hamilton cycle on `V(D) ∪ V₀`, contains every path of `J`, and
whose edges are edges of `G` or of `J`.
-/

@[expose] public section

namespace CKLOT

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-- A block of the construction of `J*`: a couple (an `AA`-path `x IA x'` and a `BB`-path
`y IB y'` of `J`) or a single (`AB`-path `x I y`), with the cycle segments `W`, `W'`. -/
inductive JBlock (V : Type*)
  | couple (x x' y y' : V) (IA IB W W' : List V)
  | single (x y : V) (I W : List V)

namespace JBlock

/-- The block as it appears in the cycle `D` of `G[A ∪ B] + J*`. -/
def dList : JBlock V → List V
  | couple x x' y y' _ _ W W' => x :: y :: (W ++ x' :: y' :: W')
  | single x y _ W => x :: y :: W

/-- The block in `D − J* + J`. -/
def dList' : JBlock V → List V
  | couple x x' y y' IA IB W W' => x :: (IA ++ x' :: (W.reverse ++ y :: (IB ++ y' :: W')))
  | single x y I W => x :: (I ++ y :: W)

/-- The paths of `J` in the block. -/
def jPaths : JBlock V → List (List V)
  | couple x x' y y' IA IB _ _ => [x :: (IA ++ [x']), y :: (IB ++ [y'])]
  | single x y I _ => [x :: (I ++ [y])]

/-- The interior vertices of the paths of `J` in the block. -/
def inner : JBlock V → List V
  | couple _ _ _ _ IA IB _ _ => IA ++ IB
  | single _ _ I _ => I

/-- The first vertex of the block. -/
def first : JBlock V → V
  | couple x _ _ _ _ _ _ _ => x
  | single x _ _ _ => x

/-- The last vertex of the block. -/
def last : JBlock V → V
  | couple _ _ _ y' _ _ _ W' => (y' :: W').getLast (List.cons_ne_nil _ _)
  | single _ y _ W => (y :: W).getLast (List.cons_ne_nil _ _)

/-- The non-fictive consecutive pairs of the block in `D` are `R`-edges. -/
def RChain (R : V → V → Prop) : JBlock V → Prop
  | couple _ x' y y' _ _ W W' => (y :: (W ++ [x'])).IsChain R ∧ (y' :: W').IsChain R
  | single _ y _ W => (y :: W).IsChain R

theorem head?_dList' (b : JBlock V) : b.dList'.head? = some b.first := by
  cases b <;> rfl

theorem getLast?_cons_eq (y : V) (W : List V) :
    (y :: W).getLast? = some ((y :: W).getLast (List.cons_ne_nil _ _)) :=
  List.getLast?_eq_getLast _

theorem getLast?_dList' (b : JBlock V) : b.dList'.getLast? = some b.last := by
  cases b with
  | couple x x' y y' IA IB W W' =>
    show (x :: (IA ++ x' :: (W.reverse ++ y :: (IB ++ y' :: W')))).getLast? =
      some ((y' :: W').getLast (List.cons_ne_nil _ _))
    rw [← getLast?_cons_eq]
    have e : x :: (IA ++ x' :: (W.reverse ++ y :: (IB ++ y' :: W'))) =
        (x :: (IA ++ x' :: (W.reverse ++ y :: IB))) ++ (y' :: W') := by simp
    rw [e, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  | single x y I W =>
    show (x :: (I ++ y :: W)).getLast? = some ((y :: W).getLast (List.cons_ne_nil _ _))
    rw [← getLast?_cons_eq]
    have e : x :: (I ++ y :: W) = (x :: I) ++ (y :: W) := by simp
    rw [e, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]

theorem dList'_ne_nil (b : JBlock V) : b.dList' ≠ [] := by
  cases b <;> simp [dList']

theorem perm_dList' (b : JBlock V) : b.dList'.Perm (b.dList ++ b.inner) := by
  cases b with
  | couple x x' y y' IA IB W W' =>
    show (x :: (IA ++ x' :: (W.reverse ++ y :: (IB ++ y' :: W')))).Perm
      (x :: (y :: (W ++ x' :: y' :: W') ++ (IA ++ IB)))
    refine List.Perm.cons x ?_
    -- `IA ++ x' :: (W⁻¹ ++ y :: (IB ++ y' :: W')) ~ y :: (W ++ x' :: y' :: W') ++ (IA ++ IB)`
    have h1 : (IA ++ x' :: (W.reverse ++ y :: (IB ++ y' :: W'))).Perm
        (y :: (W.reverse ++ x' :: y' :: W') ++ (IA ++ IB)) := by
      rw [List.perm_iff_count]
      intro a
      simp only [List.count_append, List.count_cons, List.count_reverse]
      split_ifs <;> omega
    refine h1.trans ?_
    refine List.Perm.append_right _ (List.Perm.cons y ?_)
    exact List.Perm.append_right _ (List.reverse_perm W)
  | single x y I W =>
    show (x :: (I ++ y :: W)).Perm (x :: (y :: W ++ I))
    exact List.Perm.cons x List.perm_append_comm

end JBlock

theorem getLast?_cons_append_single (x : V) (I : List V) (z : V) :
    (x :: (I ++ [z])).getLast? = some z := by
  rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  rfl

theorem chain_of_pairs {R : V → V → Prop} {l : List V} (h : ∀ a b, [a, b] <:+: l → R a b) :
    l.IsChain R :=
  (isChain_infix_pair l).imp fun a b hab => h a b hab

theorem perm_flatten_map {ι : Type*} (f f' g : ι → List V) (hf : ∀ b, (f' b).Perm (f b ++ g b)) :
    ∀ bs : List ι, ((bs.map f').flatten).Perm ((bs.map f).flatten ++ (bs.map g).flatten)
  | [] => by simp
  | b :: bs => by
    simp only [List.map_cons, List.flatten_cons]
    refine ((hf b).append (perm_flatten_map f f' g hf bs)).trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    simp only [← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

theorem pair_infix_reverse {a b : V} {l : List V} (h : [a, b] <:+: l.reverse) : [b, a] <:+: l := by
  rw [← List.reverse_infix]; simpa using h

/-- Pairs inside a block of `D − J* + J`. -/
theorem JBlock.pair_dList' {R : V → V → Prop} (b : JBlock V) (hb : b.RChain R) {u v : V}
    (h : [u, v] <:+: b.dList') :
    R u v ∨ R v u ∨ ∃ p ∈ b.jPaths, [u, v] <:+: p ∨ [v, u] <:+: p := by
  cases b with
  | couple x x' y y' IA IB W W' =>
    obtain ⟨h1, h2⟩ := hb
    have r1 : ∀ a c, [a, c] <:+: y :: (W ++ [x']) → R a c := fun a c h => rel_of_pair_infix h1 h
    have r2 : ∀ a c, [a, c] <:+: y' :: W' → R a c := fun a c h => rel_of_pair_infix h2 h
    have hJA : ∀ a c, [a, c] <:+: x :: (IA ++ [x']) →
        ∃ p ∈ (JBlock.couple x x' y y' IA IB W W').jPaths, [a, c] <:+: p ∨ [c, a] <:+: p :=
      fun a c h => ⟨_, List.mem_cons_self .., Or.inl h⟩
    have hJB : ∀ a c, [a, c] <:+: y :: (IB ++ [y']) →
        ∃ p ∈ (JBlock.couple x x' y y' IA IB W W').jPaths, [a, c] <:+: p ∨ [c, a] <:+: p :=
      fun a c h => ⟨_, by simp [JBlock.jPaths], Or.inl h⟩
    have e : (JBlock.couple x x' y y' IA IB W W').dList' =
        (x :: (IA ++ [x'])) ++ (W.reverse ++ ((y :: (IB ++ [y'])) ++ W')) := by
      simp [JBlock.dList']
    rw [e] at h
    rcases pair_infix_append.1 h with h | h | ⟨hl, hh⟩
    · exact Or.inr (Or.inr (hJA u v h))
    · rcases pair_infix_append.1 h with h | h | ⟨hl, hh⟩
      · refine Or.inr (Or.inl (r1 v u ?_))
        exact (pair_infix_reverse h).trans ⟨[y], [x'], by simp⟩
      · rcases pair_infix_append.1 h with h | h | ⟨hl, hh⟩
        · exact Or.inr (Or.inr (hJB u v h))
        · exact Or.inl (r2 u v (h.trans (List.suffix_cons _ _).isInfix))
        · have hu : u = y' := by rw [getLast?_cons_append_single] at hl; exact (Option.some_inj.1 hl).symm
          subst hu
          obtain ⟨W₀, rfl⟩ : ∃ W₀, W' = v :: W₀ := by
            cases W' with
            | nil => simp at hh
            | cons a W₀ => simp at hh; exact ⟨W₀, by rw [hh]⟩
          exact Or.inl (r2 _ _ ⟨[], W₀, by simp⟩)
      · -- `u` = first vertex of `W`, `v = y`
        have hv : v = y := by simpa using hh.symm
        subst hv
        rw [List.getLast?_reverse] at hl
        obtain ⟨W₀, rfl⟩ : ∃ W₀, W = u :: W₀ := by
          cases W with
          | nil => simp at hl
          | cons a W₀ => simp at hl; exact ⟨W₀, by rw [hl]⟩
        exact Or.inr (Or.inl (r1 _ _ ⟨[], W₀ ++ [x'], by simp⟩))
    · have hu : u = x' := by rw [getLast?_cons_append_single] at hl; exact (Option.some_inj.1 hl).symm
      subst hu
      rcases List.eq_nil_or_concat W with rfl | ⟨W₀, w, rfl⟩
      · have hv : v = y := by simpa using hh.symm
        subst hv
        exact Or.inr (Or.inl (r1 _ _ ⟨[], [], by simp⟩))
      · have hv : v = w := by simpa using hh.symm
        subst hv
        exact Or.inr (Or.inl (r1 _ _ ⟨y :: W₀, [], by simp⟩))
  | single x y I W =>
    have r1 : ∀ a c, [a, c] <:+: y :: W → R a c := fun a c h => rel_of_pair_infix hb h
    have e : (JBlock.single x y I W).dList' = (x :: (I ++ [y])) ++ W := by
      simp [JBlock.dList']
    rw [e] at h
    rcases pair_infix_append.1 h with h | h | ⟨hl, hh⟩
    · exact Or.inr (Or.inr ⟨_, List.mem_cons_self .., Or.inl h⟩)
    · exact Or.inl (r1 u v (h.trans (List.suffix_cons _ _).isInfix))
    · have hu : u = y := by rw [getLast?_cons_append_single] at hl; exact (Option.some_inj.1 hl).symm
      subst hu
      obtain ⟨W₀, rfl⟩ : ∃ W₀, W = v :: W₀ := by
        cases W with
        | nil => simp at hh
        | cons a W₀ => simp at hh; exact ⟨W₀, by rw [hh]⟩
      exact Or.inl (r1 _ _ ⟨[], W₀, by simp⟩)

theorem JBlock.jPath_infix (b : JBlock V) : ∀ p ∈ b.jPaths, p <:+: b.dList' := by
  cases b with
  | couple x x' y y' IA IB W W' =>
    intro p hp
    simp only [JBlock.jPaths, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨[], W.reverse ++ y :: (IB ++ y' :: W'), by simp [JBlock.dList']⟩
    · exact ⟨x :: (IA ++ x' :: W.reverse), W', by simp [JBlock.dList']⟩
  | single x y I W =>
    intro p hp
    simp only [JBlock.jPaths, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨[], W, by simp [JBlock.dList']⟩

/-- **Proposition 4.4.1 (ii)**, block form. -/
theorem prop_4_4_1 {R : V → V → Prop} (bs : List (JBlock V))
    (hnd : ((bs.map JBlock.dList).flatten ++ (bs.map JBlock.inner).flatten).Nodup)
    (hR : ∀ b ∈ bs, b.RChain R)
    (hbd : CycChain (fun b c : JBlock V => R b.last c.first) bs) :
    ((bs.map JBlock.dList').flatten).Nodup ∧
    (∀ v, v ∈ (bs.map JBlock.dList').flatten ↔
      v ∈ (bs.map JBlock.dList).flatten ∨ v ∈ (bs.map JBlock.inner).flatten) ∧
    CycChain (fun u v => R u v ∨ R v u ∨
      ∃ b ∈ bs, ∃ p ∈ b.jPaths, [u, v] <:+: p ∨ [v, u] <:+: p) ((bs.map JBlock.dList').flatten) ∧
    ∀ b ∈ bs, ∀ p ∈ b.jPaths, p <:+: (bs.map JBlock.dList').flatten := by
  have hperm := perm_flatten_map JBlock.dList JBlock.dList' JBlock.inner JBlock.perm_dList' bs
  refine ⟨hperm.nodup_iff.2 hnd, fun v => by rw [hperm.mem_iff, List.mem_append], ?_, ?_⟩
  · refine cycChain_flatten (by simp [JBlock.dList'_ne_nil]) ?_ ?_
    · intro l hl
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl
      refine chain_of_pairs fun u v h => ?_
      rcases b.pair_dList' (hR b hb) h with h | h | ⟨p, hp, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨b, hb, p, hp, h⟩)
    · unfold CycChain at hbd ⊢
      rw [← List.map_take, ← List.map_append, List.isChain_map]
      refine hbd.imp fun b c h x hx y hy => ?_
      rw [JBlock.getLast?_dList', Option.mem_def, Option.some.injEq] at hx
      rw [JBlock.head?_dList', Option.mem_def, Option.some.injEq] at hy
      subst hx; subst hy
      exact Or.inl h
  · intro b hb p hp
    exact (b.jPath_infix p hp).trans (List.infix_of_mem_flatten (List.mem_map_of_mem hb))

end CKLOT
