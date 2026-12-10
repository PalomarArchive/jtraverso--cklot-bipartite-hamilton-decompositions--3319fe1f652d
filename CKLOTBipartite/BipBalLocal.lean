/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipBalExt

/-!
# Local balance of `{e, f}` pairs (proof of Lemma 5.5.3)

An arc `e` from `V_a` to `V_b` and a balancing arc `f` from `V_{b-1}` to `V_{a+1}` together are
locally balanced with respect to the cycle `V_0 → V_1 → ⋯` (memoir: "`{e_r, f_r}` is locally
balanced for each `r`"; `(b1)`: `A_iB_{i'}` is balanced by `A_{i'}B_i`, `(b2)`: `B_iA_{i'}` by
`B_{i'-1}A_{i+1}`, on `C = A₁B₁A₂B₂⋯`). `balanced_union_bal`: if every arc `d ∈ D` has such a
balancing arc `bal d`, then `D ∪ bal(D)` is locally balanced.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- **`D ∪ bal(D)` is locally balanced.** -/
theorem balanced_union_bal {k : ℕ} (cl : Fin k → Finset X) (D : Finset (X × X))
    (bal : X × X → X × X) (hinj : Set.InjOn bal D) (hdisj : Disjoint D (D.image bal))
    (h1 : ∀ d ∈ D, ∀ t, (bal d).1 ∈ cl t ↔ d.2 ∈ cl (finRotate k t))
    (h2 : ∀ d ∈ D, ∀ t, (bal d).2 ∈ cl (finRotate k t) ↔ d.1 ∈ cl t) (t : Fin k) :
    #((D ∪ D.image bal).filter (·.1 ∈ cl t)) =
      #((D ∪ D.image bal).filter (·.2 ∈ cl (finRotate k t))) := by
  rw [filter_union, filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj),
    card_union_of_disjoint (disjoint_filter_filter hdisj), filter_image, filter_image,
    card_image_of_injOn (hinj.mono (coe_subset.mpr (filter_subset _ _))),
    card_image_of_injOn (hinj.mono (coe_subset.mpr (filter_subset _ _)))]
  have e1 : (D.filter fun d => (bal d).1 ∈ cl t) = D.filter (·.2 ∈ cl (finRotate k t)) :=
    filter_congr fun d hd => h1 d hd t
  have e2 : (D.filter fun d => (bal d).2 ∈ cl (finRotate k t)) = D.filter (·.1 ∈ cl t) :=
    filter_congr fun d hd => h2 d hd t
  rw [e1, e2, add_comm]

end CKLOT
