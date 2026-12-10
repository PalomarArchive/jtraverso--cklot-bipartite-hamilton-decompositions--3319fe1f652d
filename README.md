# Edge-disjoint Hamilton cycles in near-bipartite graphs (CKLOT, Theorem 1.3.8) in Lean 4

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

Source: B. Csaba, D. Kühn, A. Lo, D. Osthus, A. Treglown, *Proof of the 1-factorization and
Hamilton decomposition conjectures*, Memoirs of the American Mathematical Society 244 (2016),
no. 1154 (arXiv:1401.4159), **Theorem 1.3.8**. The formalization is by a different author; the
memoir's authors were not involved.

**Theorem (CKLOT, Theorem 1.3.8; formal version `CKLOT.theorem138`).** For every `α > 0` there
are `ε_ex > 0` and `n₀` such that the following holds. Let `F` be an `ε_ex`-bipartite graph on
`n ≥ n₀` vertices with `δ(F) ≥ (1/2 − ε_ex) n`, and let `G` be a `D`-regular spanning subgraph of
`F` with `n/100 ≤ D ≤ (1/2 − α) n` and `D` even. Then `F` contains `D/2` edge-disjoint Hamilton
cycles.

The audited statement is in [`CKLOTBipartiteChallenge.lean`](CKLOTBipartiteChallenge.lean),
which imports only Mathlib:

```lean
def Theorem138 : Prop :=
  ∀ α : ℝ, 0 < α → ∃ εex : ℝ, 0 < εex ∧ ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj] (D : ℕ),
    n₀ ≤ Fintype.card V → IsEpsBipartite F εex →
    (∀ v, (1 / 2 - εex) * (Fintype.card V : ℝ) ≤ F.degree v) → G ≤ F →
    G.IsRegularOfDegree D → (Fintype.card V : ℝ) / 100 ≤ D →
    (D : ℝ) ≤ (1 / 2 - α) * Fintype.card V → Even D →
    ∃ T : Fin (D / 2) → List V, ∃ E : Fin (D / 2) → V → V → Prop,
      (∀ s, (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ CycChain (E s) (T s)) ∧
      (∀ s u v, E s u v → F.Adj u v) ∧ (∀ s u v, E s u v → E s v u) ∧
      (∀ s t u v, s ≠ t → E s u v → ¬ E t u v)

theorem theorem138 : Theorem138.{u}
```

* `pairs G A B`: ordered pairs `(a, b)` with `a ∈ A`, `b ∈ B`, `a ~ b`; `#(pairs G A A) = 2 e(A)`.
* `IsEpsBipartite G ε`: some `A` with `|A| = ⌊n/2⌋` has `e(A) ≤ ε n²` and `e(V ∖ A) ≤ ε n²`
  (the memoir's definition in §1.3.1).
* `CycChain R L`: the list `L`, read cyclically, follows `R`.
* The `D/2` Hamilton cycles are lists `T s` without repetitions that contain every vertex, whose
  cyclically consecutive entries are `E s`-related. The relations `E s` are symmetric, contained
  in the adjacency of `F`, and pairwise disjoint, so the cycles are edge-disjoint. When the
  hypotheses can hold with `n ≥ 1`, `D` is even and positive, so `D ≥ 2` and `n ≥ 5`; the lists
  are then genuine Hamilton cycles of length `n ≥ 5`.

The quantifiers are those of the memoir ("for each `α > 0` there are `ε_ex > 0` and `n₀`").
`ε_ex` is an explicit function of `α` in the proof (`BipTheorem138Final.lean`); `n₀` is not
computed. For `α ≥ 1/2` the hypotheses `n/100 ≤ D ≤ (1/2 − α) n` force `n = 0`, and the statement
holds trivially.

## Structure of the proof

The development follows Chapter 4 (§§4.2, 4.3, 4.6) and §5.5 of the memoir: 61 modules under
`CKLOTBipartite/`, about 19 700 lines.

* `BipStatement.lean`: `IsEpsBipartite` and `Theorem138`, with sanity lemmas
  (`isEpsBipartite_bot`, `isEpsBipartite_mono`).
* §4.2, bi-frameworks: Lemmas 4.2.4–4.2.11 and Corollary 4.2.12 (`BipFramework`, `BipBalanced`,
  `BipPathSys`, `BipMatchings`, `BipLemma427` … `BipLemma4211`). Lemma 4.2.8, which the memoir
  cites from Kühn–Lo–Osthus–Staden, is proved here directly (`BipBlockHam`, `BipHamExtend`).
* §4.3, partitions and balanced exceptional systems: Lemma 4.3.1 (`BipPartition431`, with
  Lemma 1.4.7 in `BipRandomPartition` and `BipQuadSampling`), Lemmas 4.3.2–4.3.9 and
  Corollary 4.3.10 (`BipSlices432` … `BipCor4310`).
* §4.6 and §5.5: Lemma 4.6.1 (`BipLemma461*`), using Proposition 5.5.1 and Lemmas 5.5.2–5.5.3
  (`BipStar*`, `BipCyclicSys`, `BipGroupSys`, `BipBal*`, `BipSegCycle`) and Lemma 5.4.1 for
  general balanced extensions (`BipGen*`).
* `BipThm138Aux`, `BipThm138Num`, `BipTheorem138`, `BipTheorem138Final`: the proof of
  Theorem 1.3.8 in §4.6, with the explicit constants
  `α₀ = min α (1/8)`, `ε = 1/10240`, `p = α₀/1000`, `η = ε² α₀/16`, `K = 2⌈384/(ε² p)⌉ + 2`, …,
  `ε_ex = (β/32)²`.

The theorems of Chapter 4 that are only needed for Theorem 1.3.5 (the robust decomposition
lemma for the bipartite case, Lemma 4.5.3, and §4.7) are not used and not formalized here.

## Dependencies (lake `require`, pinned; no code is copied)

* [cklot-two-cliques-hamilton-decompositions](https://github.com/jtraverso/cklot-two-cliques-hamilton-decompositions)
  @ `9abc84c` (PALOMAR-2026-12-09-000030, Theorem 1.3.3 of the same memoir). 47 of its modules
  are imported: edge counting (`pairs`), the trichotomy, cyclic lists (`CycChain`), frameworks,
  exceptional systems, random partitions, the cyclic-system machinery of Chapter 5 (Walecki
  orderings, Lemma 5.1.1, 1-factors, merging, Lemma 5.4.1 for home-local path sequences) and
  Lemmas 2.6.x/2.7.x helpers.
* [dense-hamilton-decompositions](https://github.com/jtraverso/dense-hamilton-decompositions) @
  `7243fec` (PALOMAR-2026-11-30-000040): `DenseHamDecomp.Robust`.
* [overfull-criteria](https://github.com/jtraverso/overfull-criteria) @ `6a0889e` (version 2 of
  PALOMAR-2026-11-22-000032): robust expanders, Hamilton cycles in robust outexpanders, Vizing's
  theorem with equitable recolouring, Hall-type and flow lemmas, uniform sampling.
* [walecki-decompositions](https://github.com/jtraverso/walecki-decompositions) @ `5e8a6ea`
  (PALOMAR-2026-11-08-000007), through the previous packages.

Some files generalise lemmas of these entries and follow their proofs; each names what it
generalises. `BipGenFactors`, `BipGenMerge*` and `BipGenHamilton` extend the 1-factor, merging
and Lemma 5.4.1 arguments of PALOMAR-2026-12-09-000030 from home-local matchings to general
balanced path sequences. `BipDirRobust` is the digraph version of `DenseHamDecomp.Robust`.

## Building

Lean `v4.35.0-rc3`, Mathlib `v4.35.0-rc3`:

```
lake exe cache get
lake build
```

The dependency overfull-criteria is large: about 860 of its modules are compiled the first time.
The only axioms are `propext`, `Classical.choice` and `Quot.sound`. The declaration
`thm138_main` needs about 64 million heartbeats (set locally).
