module

public import Cartwright1956.Theorems.Paths

/-! # The structure theorem and its consequences (pp. 286-287) -/

@[expose] public section

namespace Cartwright1956

variable {V : Type*}

/-- **Structure theorem** (`p286:thm-structure`). An s-graph is balanced if and only if its points can be
separated into two mutually exclusive subsets such that each positive line joins two points of the same
subset and each negative line joins points from different subsets. -/
theorem structure_theorem (G : SGraph V) : G.Balanced ↔ ∃ E₁ E₂ : Set V, G.IsSeparation E₁ E₂ := by
  sorry

/-- **P. 287** (`p287:empty`). The structure theorem does not preclude that one of the two subsets is
empty: when a graph contains only positive lines, all points and no point are such subsets. -/
theorem isSeparation_univ_empty {G : SGraph V} (h : G.neg = ⊥) : G.IsSeparation Set.univ ∅ := by
  sorry

/-- **P. 287** (`p287:empty-connected`). When a connected graph contains only positive lines, one of the
two subsets of the structure theorem is empty, however they are chosen. -/
theorem IsSeparation.eq_empty_or_eq_empty {G : SGraph V} (hconn : G.graph.Connected) (h : G.neg = ⊥)
    {E₁ E₂ : Set V} (hE : G.IsSeparation E₁ E₂) : E₁ = ∅ ∨ E₂ = ∅ := by
  sorry

/-- **P. 287** (`p287:influence-within`). In a balanced group any influence from one point to another
within the same clique is positive, even if it passes through individuals outside of the clique. The
influence along a path has the sign of the path. -/
theorem IsSeparation.pathSign_eq_one {G : SGraph V} {E₁ E₂ : Set V} (hE : G.IsSeparation E₁ E₂)
    {A B : V} (p : G.graph.Walk A B) (h : (A ∈ E₁ ∧ B ∈ E₁) ∨ (A ∈ E₂ ∧ B ∈ E₂)) :
    G.pathSign p = 1 := by
  sorry

/-- **P. 287** (`p287:influence-between`). In a balanced group the influence is negative if it goes from
a person in one clique to a person in the other. -/
theorem IsSeparation.pathSign_eq_neg_one {G : SGraph V} {E₁ E₂ : Set V} (hE : G.IsSeparation E₁ E₂)
    {A B : V} (p : G.graph.Walk A B) (h : (A ∈ E₁ ∧ B ∈ E₂) ∨ (A ∈ E₂ ∧ B ∈ E₁)) :
    G.pathSign p = -1 := by
  sorry

end Cartwright1956
