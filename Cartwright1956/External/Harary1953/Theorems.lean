module

public import Cartwright1956.Basic.Combinatorics.SimpleGraph.EdgeProd

/-! # Harary (1953): paths, and the structure theorem

F. Harary, *On the notion of balance of a signed graph*, Michigan Mathematical Journal 2 (1953-54),
143-146, <https://doi.org/10.1307/mmj/1028989917>. A signed graph has a set of points and two disjoint
sets of lines, `L⁺` and `L⁻`; here these are the graphs `pos` and `neg`. -/

@[expose] public section

namespace External.Harary1953

variable {V : Type*}

open Classical in
/-- The sign of a line: `-1` for a line of `L⁻`. -/
noncomputable def lineSign (neg : SimpleGraph V) (e : Sym2 V) : ℤˣ := if e ∈ neg.edgeSet then -1 else 1

/-- A signed graph is in balance if all its cycles are positive (p. 143). -/
def Balanced (pos neg : SimpleGraph V) : Prop :=
  ∀ (u : V) (p : (pos ⊔ neg).Walk u u), p.IsCycle → p.edgeProd (lineSign neg) = 1

/-- **Theorem 2** (`harary1953:theorem2`). A signed graph is balanced if and only if for each pair of
distinct points `A`, `B` all paths joining `A` and `B` have the same sign. -/
theorem theorem2 (pos neg : SimpleGraph V) :
    Balanced pos neg ↔ ∀ A B, A ≠ B → ∀ p q : (pos ⊔ neg).Walk A B, p.IsPath → q.IsPath →
      p.edgeProd (lineSign neg) = q.edgeProd (lineSign neg) := by
  sorry

/-- **Theorem 3** (`harary1953:theorem3`). A signed graph is balanced if and only if its point set can
be partitioned into two disjoint subsets `E₁`, `E₂` in such a way that each positive line joins two
points of the same subset and each negative line joins two points of different subsets. -/
theorem theorem3 {pos neg : SimpleGraph V} (h : Disjoint pos neg) :
    Balanced pos neg ↔ ∃ E₁ E₂ : Set V, IsCompl E₁ E₂ ∧
      (∀ A B, pos.Adj A B → (A ∈ E₁ ∧ B ∈ E₁) ∨ (A ∈ E₂ ∧ B ∈ E₂)) ∧
      (∀ A B, neg.Adj A B → (A ∈ E₁ ∧ B ∈ E₂) ∨ (A ∈ E₂ ∧ B ∈ E₁)) := by
  sorry

end External.Harary1953
